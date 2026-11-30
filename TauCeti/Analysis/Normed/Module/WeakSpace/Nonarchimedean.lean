/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Topology.MetricSpace.SphericallyComplete
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import TauCeti.Analysis.LocallyConvex.HahnBanach.Nonarchimedean
import TauCeti.Analysis.Normed.Module.Bases.Orthogonal
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.Normed.Module.Seminorm.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.MetricSpace.Ultra.SeparationQuotient

/-!
# The nonarchimedean Schur property for ultrametric seminormed spaces

Over a spherically complete normed field `K`, every weakly convergent sequence in an
ultrapseudometric seminormed `K`-space converges in the original topology:
a sequence `u : ℕ → V` converges to `x` if and only if `f (u n) → f x` for every continuous
linear functional `f : StrongDual K V`
(`TauCeti.tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete`), equivalently if and only
if `toWeakSpace K V (u n) → toWeakSpace K V x`
(`TauCeti.tendsto_toWeakSpace_iff_of_sphericallyComplete`).

The proof passes to `SeparationQuotient V` to make the space normed, and then uses a gliding-hump
construction. If a weakly null sequence stays bounded away from `0` by `c > 0`, contractive
projections onto finite-dimensional subspaces (coming from spherical completeness of `K`) keep the
distance of later terms to the span of earlier chosen terms bounded below by `c`. Exact
norm-preserving Hahn–Banach separation then modifies a sequence of dual functionals bounded by
`c⁻¹` inductively so that they agree and take the value `1` on all earlier terms, and a final
Hahn–Banach extension yields a single continuous functional taking the value `1` on the extracted
subsequence, contradicting weak nullity.

## Main results

* `TauCeti.tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete`: over a spherically
  complete normed field, sequential convergence in an ultrapseudometric seminormed space is
  equivalent to weak sequential convergence in terms of `StrongDual`.
* `TauCeti.tendsto_toWeakSpace_iff_of_sphericallyComplete`: sequential convergence in
  `WeakSpace K V` is equivalent to convergence in `V`.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §9, Proposition 9.9.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued Fields*,
  Cambridge Studies in Advanced Mathematics 119, Cambridge University Press, 2010, Theorem 4.2.15.
-/

public section

open Filter Metric Set Submodule Topology

namespace TauCeti

section Helpers

private theorem exists_strongDual_eq_zero_apply_eq_one_norm_le_of_proj {K V : Type*}
    [NormedField K] [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [SeminormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {F : Submodule K V} (P : V →L[K] F) (hPF : ∀ y : F, P y = y)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) {v : V} {c : ℝ} (hc : 0 < c) (hv : c ≤ ‖v‖)
    (hPv : ‖(P v : V)‖ < c) :
    ∃ h : StrongDual K V, (∀ y ∈ F, h y = 0) ∧ h v = 1 ∧ ∀ x, ‖h x‖ ≤ c⁻¹ * ‖x‖ := by
  have hinf : c ≤ Metric.infDist v (F : Set V) :=
    hv.trans_eq (F.infDist_eq_norm_of_proj_norm_le P.toLinearMap hPF hP (hPv.trans_le hv)).symm
  have hdist (y : V) (hy : y ∈ F) : c ≤ (normSeminorm K V) (y - v) :=
    hinf.trans (by simpa only [coe_normSeminorm, ← dist_eq_norm, dist_comm] using
      Metric.infDist_le_dist_of_mem hy (x := v))
  exact F.exists_strongDual_eq_zero_apply_eq_one_norm_le_of_isNonarchimedean
    IsUltrametricDist.isNonarchimedean_norm continuous_norm hc hdist

private structure GlidingState (K V : Type*) [NormedField K]
    [SeminormedAddCommGroup V] [NormedSpace K V] (u : ℕ → V) (c : ℝ) (k : ℕ) where
  idx : Fin (k + 1) → ℕ
  strictMono : StrictMono idx
  g : StrongDual K V
  norm_le : ∀ x, ‖g x‖ ≤ c⁻¹ * ‖x‖
  eval_one : ∀ j : Fin (k + 1), g (u (idx j)) = 1

private theorem exists_next_glidingState {K V : Type*} [NormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) {k : ℕ}
    (st : GlidingState K V u c k) :
    ∃ st' : GlidingState K V u c (k + 1), ∀ j : Fin (k + 1), st'.idx j.castSucc = st.idx j := by
  have : CompleteSpace K := SphericallyCompleteSpace.completeSpace K
  -- Project onto the finite-dimensional span `F` of the already chosen terms; since `u` is weakly
  -- null and `F` has separating dual, `P (u m) → 0`.
  let F : Submodule K V := Submodule.span K (Set.range fun j : Fin (k + 1) ↦ u (st.idx j))
  have : FiniteDimensional K F := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : SphericallyCompleteSpace F :=
    sphericallyCompleteSpace_of_finiteDimensional (K := K) (E := F)
  obtain ⟨P, hPF, hP⟩ := F.exists_proj_norm_le_of_sphericallyComplete
  have : SeparatingDual K F := separatingDual_of_sphericallyComplete K F
  have hPu : Tendsto (fun m ↦ P (u m)) atTop (𝓝 0) :=
    (tendsto_toWeakSpace_iff_of_finiteDimensional (𝕜 := K)).1
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ by
        simpa only [ContinuousLinearMap.comp_apply, map_zero] using hu (f.comp P))
  -- Choose `m > st.idx last` with `c ≤ ‖u m‖`, `‖st.g (u m)‖ < 1`, and `‖P (u m)‖ < c`.
  have hev : ∀ᶠ m in atTop, st.idx (Fin.last k) < m ∧ ‖st.g (u m)‖ < 1 ∧ ‖(P (u m) : V)‖ < c :=
    (eventually_gt_atTop (st.idx (Fin.last k))).and
      (((hu st.g).norm.eventually (gt_mem_nhds (by simp))).and
        ((hPu.norm).eventually (gt_mem_nhds (by simpa using hc))))
  obtain ⟨m, hcm, hm_lt, hgm, hPm⟩ := (hfreq.and_eventually hev).exists
  -- Separate `u m` from `F` and adjust `st.g` so it takes `1` at `u m` without changing `F`.
  obtain ⟨h, hhF, hhm, hh_le⟩ := exists_strongDual_eq_zero_apply_eq_one_norm_le_of_proj P hPF hP hc
    hcm hPm
  have hcoeff_norm : ‖1 - st.g (u m)‖ = 1 := norm_one_sub_of_norm_lt_one hgm
  let g' : StrongDual K V := st.g + (1 - st.g (u m)) • h
  have hg'_norm (x : V) : ‖g' x‖ ≤ c⁻¹ * ‖x‖ := by
    rw [add_apply, smul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (st.norm_le x) ?_)
    rw [norm_smul, hcoeff_norm, one_mul]
    exact hh_le x
  let idx' : Fin (k + 2) → ℕ := Fin.snoc st.idx m
  have hmono' : StrictMono idx' := fun a b hab ↦ by
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hab)
    rcases b.eq_castSucc_or_eq_last with ⟨b, rfl⟩ | rfl
    · simpa [idx'] using st.strictMono (by simpa using hab)
    · simpa [idx'] using (st.strictMono.monotone (Fin.le_last a)).trans_lt hm_lt
  have heval' : ∀ j : Fin (k + 2), g' (u (idx' j)) = 1 := Fin.lastCases (by simp [idx', g', hhm])
    fun j' ↦ by simp [idx', g', hhF _ (Submodule.subset_span ⟨j', rfl⟩), st.eval_one j']
  exact ⟨⟨idx', hmono', g', hg'_norm, heval'⟩, fun j ↦ by simp [idx']⟩

private theorem exists_glidingFamily {K V : Type*} [NormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) :
    ∃ (n : ℕ → ℕ) (g : ℕ → StrongDual K V),
      StrictMono n ∧ (∀ k x, ‖g k x‖ ≤ c⁻¹ * ‖x‖) ∧ (∀ k j, j ≤ k → g k (u (n j)) = 1) := by
  classical
  have hbase : Nonempty (GlidingState K V u c 0) := by
    obtain ⟨n₀, hn₀⟩ := hfreq.exists
    have hdist (y : V) (hy : y ∈ (⊥ : Submodule K V)) : c ≤ (normSeminorm K V) (y - u n₀) := by
      rw [(Submodule.mem_bot K).1 hy, zero_sub, coe_normSeminorm, norm_neg]
      exact hn₀
    obtain ⟨g₀, -, hg₀_apply, hg₀_norm⟩ :=
      (⊥ : Submodule K V).exists_strongDual_eq_zero_apply_eq_one_norm_le_of_isNonarchimedean
        IsUltrametricDist.isNonarchimedean_norm continuous_norm hc hdist
    exact ⟨⟨fun _ ↦ n₀, fun a b hab ↦ absurd hab (by omega), g₀, hg₀_norm, fun _ ↦ hg₀_apply⟩⟩
  let step : ∀ k (st : GlidingState K V u c k),
      { st' : GlidingState K V u c (k + 1) // ∀ j : Fin (k + 1), st'.idx j.castSucc = st.idx j } :=
    fun _ st ↦ let h := exists_next_glidingState hu hc hfreq st; ⟨h.choose, h.choose_spec⟩
  let st : ∀ k, GlidingState K V u c k := Nat.rec hbase.some fun k s ↦ (step k s).val
  let n (k : ℕ) : ℕ := (st k).idx (Fin.last k)
  have hst_cast (k : ℕ) (j : Fin (k + 1)) : (st (k + 1)).idx j.castSucc = (st k).idx j :=
    (step k (st k)).property j
  have hst_eq : ∀ k j (hjk : j ≤ k), (st k).idx ⟨j, Nat.lt_succ_of_le hjk⟩ = n j := by
    intro k
    induction k with
    | zero => intro j hjk; obtain rfl : j = 0 := Nat.le_zero.1 hjk; rfl
    | succ k ih =>
      intro j hjk
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · rfl
      · exact (hst_cast k ⟨j, hlt⟩).trans (ih j (Nat.lt_succ_iff.1 hlt))
  refine ⟨n, fun k ↦ (st k).g, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ (st k).norm_le,
    fun k j hjk ↦ ?_⟩
  · have hk : n k = (st (k + 1)).idx (Fin.last k).castSucc := (hst_cast k (Fin.last k)).symm
    rw [hk]
    exact (st (k + 1)).strictMono (Fin.castSucc_lt_last _)
  · simpa [hst_eq k j hjk] using (st k).eval_one ⟨j, Nat.lt_succ_of_le hjk⟩

private theorem exists_strongDual_subseq_apply_eq_one {K V : Type*} [NormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) :
    ∃ (n : ℕ → ℕ) (G : StrongDual K V), StrictMono n ∧ ∀ j, G (u (n j)) = 1 := by
  obtain ⟨n, g, hn_mono, hg_norm, hg_one⟩ := exists_glidingFamily hu hc hfreq
  let p (k : ℕ) : V →ₗ.[K] K := (g k).toLinearMap.toPMap (Submodule.span K (u ∘ n '' Set.Iic k))
  have hp_le {k m : ℕ} (hkm : k ≤ m) : p k ≤ p m := by
    refine ⟨Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 hkm)), ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (hxy : x = y)
    subst hxy
    refine LinearMap.eqOn_span (s := u ∘ n '' Set.Iic k) (f := (g k).toLinearMap)
      (g := (g m).toLinearMap) ?_ hx
    rintro _ ⟨j, hj, rfl⟩
    exact (hg_one k j hj).trans (hg_one m j (hj.trans hkm)).symm
  have hc_dir : DirectedOn (· ≤ ·) (Set.range p) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
    exact ⟨p (max k₁ k₂), ⟨_, rfl⟩, hp_le (le_max_left _ _), hp_le (le_max_right _ _)⟩
  let f : V →ₗ.[K] K := LinearPMap.sSup (Set.range p) hc_dir
  let cInv : NNReal := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  have hf_bound (x : f.domain) : ‖f x‖ ≤ (cInv • normSeminorm K V) x := by
    obtain ⟨_, ⟨k, rfl⟩, hx⟩ :=
      (LinearPMap.mem_domain_sSup_iff (Set.range_nonempty p) hc_dir).1 x.property
    have hfx : f x = g k x := by
      simpa [f, p] using LinearPMap.sSup_apply hc_dir ⟨k, rfl⟩ ⟨x, hx⟩
    rw [hfx]
    exact hg_norm k x
  obtain ⟨G, hGf, -⟩ := f.toFun.exists_continuous_extension_norm_le_of_isNonarchimedean
    (IsNonarchimedean.smul_seminorm (p := normSeminorm K V)
      IsUltrametricDist.isNonarchimedean_norm cInv)
    (continuous_norm.const_smul cInv) hf_bound
  refine ⟨n, G, hn_mono, fun j ↦ ?_⟩
  have hmemj : u (n j) ∈ (p j).domain := Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩
  let xj : f.domain := ⟨u (n j), (LinearPMap.le_sSup hc_dir ⟨j, rfl⟩).1 hmemj⟩
  calc G (u (n j)) = f xj := hGf xj
    _ = g j (u (n j)) := by
      simpa [f, p, xj] using LinearPMap.sSup_apply hc_dir ⟨j, rfl⟩ ⟨u (n j), hmemj⟩
    _ = 1 := hg_one j j le_rfl

private theorem tendsto_zero_of_forall_strongDual_tendsto_normed {K V : Type*}
    [NormedField K] [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V] {u : ℕ → V}
    (hu : ∀ f : StrongDual K V, Tendsto (fun n ↦ f (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  by_contra hne
  obtain ⟨c, hc, hfreq⟩ : ∃ c > 0, ∃ᶠ n in atTop, c ≤ ‖u n‖ := by
    obtain ⟨s, hs, hfs⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
    obtain ⟨c, hc, hcs⟩ := Metric.mem_nhds_iff.1 hs
    exact ⟨c, hc, hfs.mono fun n hn ↦ not_lt.1 fun hlt ↦ hn (hcs (mem_ball_zero_iff.2 hlt))⟩
  obtain ⟨n, G, hn_mono, hG⟩ := exists_strongDual_subseq_apply_eq_one hu hc hfreq
  have hlim : Tendsto (fun j ↦ G (u (n j))) atTop (𝓝 0) :=
    (hu G).comp hn_mono.tendsto_atTop
  simp_rw [hG] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.1 hlim)

end Helpers

section Schur

variable {K V : Type*} [NormedField K] [SphericallyCompleteSpace K]
  [SeminormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

/-- **Nonarchimedean Schur property** for ultrapseudometric seminormed spaces: over a spherically
complete normed field, a sequence converges in norm (or seminorm) if and only if every continuous
linear functional converges along it. -/
theorem tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete {u : ℕ → V} {x : V} :
    Tendsto u atTop (𝓝 x) ↔ ∀ f : StrongDual K V, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
  refine ⟨fun h f ↦ (f.continuous.tendsto x).comp h, fun h ↦ ?_⟩
  by_cases hzero : ∀ y : V, ‖y‖ = 0
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp [hzero]
  push Not at hzero
  obtain ⟨v₀, hv₀⟩ := hzero
  have : IsUltrametricDist K := IsUltrametricDist.of_module_of_norm_ne_zero hv₀
  let q := SeparationQuotient.mkCLM K V
  have hq : ∀ f : StrongDual K (SeparationQuotient V),
      Tendsto (fun n ↦ f (q (u n - x))) atTop (𝓝 0) := fun f ↦ by
    simpa [q, map_sub, sub_self] using (h (f.comp q)).sub_const (f (q x))
  have hlim := tendsto_zero_of_forall_strongDual_tendsto_normed hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq_norm (y : V) : ‖q y‖ = ‖y‖ := SeparationQuotient.norm_mk y
  simpa only [hq_norm, norm_zero] using hlim.norm

/-- Over a spherically complete normed field, a sequence in an ultrapseudometric seminormed space
converges weakly in `WeakSpace K V` if and only if it converges in the original topology. -/
theorem tendsto_toWeakSpace_iff_of_sphericallyComplete {u : ℕ → V} {x : V} :
    Tendsto (fun n ↦ toWeakSpace K V (u n)) atTop (𝓝 (toWeakSpace K V x)) ↔
      Tendsto u atTop (𝓝 x) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.trans
    tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete.symm

end Schur

end TauCeti
