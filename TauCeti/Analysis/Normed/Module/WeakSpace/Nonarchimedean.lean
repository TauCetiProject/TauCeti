/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Topology.MetricSpace.SphericallyComplete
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

private theorem tendsto_proj_zero_of_weakly_null {K V F : Type*} [NormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [SeminormedAddCommGroup V] [NormedSpace K V]
    [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F] [FiniteDimensional K F]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    (P : V →L[K] F) : Tendsto (fun m ↦ P (u m)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_basis_isTOrthogonalFamily_one_of_sphericallyComplete (K := K) (E := F)
  have hcoord (i : Fin (Module.finrank K F)) :
      Tendsto (fun m ↦ b.repr (P (u m)) i) atTop (𝓝 0) := by
    have hbi : 0 < ‖b i‖ := norm_pos_iff.2 (b.ne_zero i)
    have hbound (y : F) : ‖b.repr y i‖ ≤ ‖b i‖⁻¹ * ‖y‖ := by
      have horth := hb.mul_norm_smul_le (Finset.mem_univ i) (b.repr y)
      rw [b.sum_repr, NNReal.coe_one, one_mul, norm_smul] at horth
      exact (le_div_iff₀ hbi).2 horth |>.trans_eq (div_eq_inv_mul _ _)
    let φ : StrongDual K F :=
      { toLinearMap := b.coord i
        cont := by
          refine continuous_of_continuousAt_zero (b.coord i) ?_
          rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
            (by simpa using (continuous_norm (E := F)).tendsto 0 |>.const_mul ‖b i‖⁻¹) }
    simpa [φ] using hu (φ.comp P)
  have hsum : Tendsto (fun m ↦ ∑ i, b.repr (P (u m)) i • b i) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)
  simpa only [b.sum_repr] using hsum

private theorem exists_next_glidingState {K V : Type*} [NormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) {k : ℕ}
    (st : GlidingState K V u c k) :
    ∃ st' : GlidingState K V u c (k + 1), ∀ j : Fin (k + 1), st'.idx j.castSucc = st.idx j := by
  have : CompleteSpace K := SphericallyCompleteSpace.completeSpace K
  -- Project onto the finite-dimensional span `F` of the already chosen terms; since `u` is weakly
  -- null and `F` is finite-dimensional, `P (u m) → 0`.
  let F : Submodule K V := Submodule.span K (Set.range fun j : Fin (k + 1) ↦ u (st.idx j))
  have : FiniteDimensional K F := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : SphericallyCompleteSpace F :=
    sphericallyCompleteSpace_of_finiteDimensional (K := K) (E := F)
  obtain ⟨P, hPF, hP⟩ := F.exists_proj_norm_le_of_sphericallyComplete
  have hPu : Tendsto (fun m ↦ P (u m)) atTop (𝓝 0) := tendsto_proj_zero_of_weakly_null hu P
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

private theorem exists_linearMap_span_range_eq_of_eqOn {K V W : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (w : ℕ → V) (g : ℕ → V →ₗ[K] W)
    (hagree : ∀ ⦃k m j : ℕ⦄, j ≤ k → j ≤ m → g k (w j) = g m (w j)) :
    ∃ f : Submodule.span K (Set.range w) →ₗ[K] W,
      (∀ x, ∃ k, f x = g k x) ∧
        ∀ k (x : Submodule.span K (Set.range w)),
          (x : V) ∈ Submodule.span K (w '' Set.Iic k) → f x = g k x := by
  classical
  let U : Submodule K V := Submodule.span K (Set.range w)
  have hx_span (x : U) : ∃ k : ℕ, (x : V) ∈ Submodule.span K (w '' Set.Iic k) := by
    obtain ⟨d, hd_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 x.property
    refine ⟨d.support.sup id, ?_⟩
    rw [← hd_eq, Finsupp.sum]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, Set.mem_Iic.2 (Finset.le_sup (f := id) hj), rfl⟩)
  have hg_agree {k m : ℕ} {x : V} (hk : x ∈ Submodule.span K (w '' Set.Iic k)) (hkm : k ≤ m) :
      g k x = g m x := by
    refine LinearMap.eqOn_span (s := w '' Set.Iic k) ?_ hk
    rintro y ⟨j, hj, rfl⟩
    exact hagree hj (hj.trans hkm)
  have hg_indep {k m : ℕ} {x : V} (hk : x ∈ Submodule.span K (w '' Set.Iic k))
      (hm : x ∈ Submodule.span K (w '' Set.Iic m)) : g k x = g m x :=
    (hg_agree hk (le_max_left k m)).trans (hg_agree hm (le_max_right k m)).symm
  let kOf (x : U) : ℕ := (hx_span x).choose
  have hkOf (x : U) : (x : V) ∈ Submodule.span K (w '' Set.Iic (kOf x)) := (hx_span x).choose_spec
  let f : U →ₗ[K] W :=
    { toFun x := g (kOf x) x
      map_add' x y := by
        let M := max (kOf x) (kOf y)
        have hxM : (x : V) ∈ Submodule.span K (w '' Set.Iic M) :=
          Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (le_max_left _ _))) (hkOf x)
        have hyM : (y : V) ∈ Submodule.span K (w '' Set.Iic M) :=
          Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (le_max_right _ _))) (hkOf y)
        rw [hg_indep (hkOf (x + y)) (Submodule.add_mem _ hxM hyM), Submodule.coe_add, map_add,
          hg_indep hxM (hkOf x), hg_indep hyM (hkOf y)]
      map_smul' a x := by
        rw [hg_indep (hkOf (a • x)) (Submodule.smul_mem _ a (hkOf x)), Submodule.coe_smul,
          map_smul, RingHom.id_apply] }
  exact ⟨f, fun x ↦ ⟨kOf x, rfl⟩, fun k x hxk ↦ hg_indep (hkOf x) hxk⟩

private theorem exists_strongDual_subseq_apply_eq_one {K V : Type*} [NormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) :
    ∃ (n : ℕ → ℕ) (G : StrongDual K V), StrictMono n ∧ ∀ j, G (u (n j)) = 1 := by
  obtain ⟨n, g, hn_mono, hg_norm, hg_one⟩ := exists_glidingFamily hu hc hfreq
  obtain ⟨f, hf_ex, hf_eq⟩ := exists_linearMap_span_range_eq_of_eqOn (fun j ↦ u (n j))
    (fun k ↦ (g k).toLinearMap) fun k m j hjk hjm ↦ (hg_one k j hjk).trans (hg_one m j hjm).symm
  let cInv : NNReal := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  have hf_bound (x : Submodule.span K (Set.range fun j ↦ u (n j))) :
      ‖f x‖ ≤ (cInv • normSeminorm K V) x := by
    obtain ⟨k, hk⟩ := hf_ex x
    rw [hk]
    exact hg_norm k x
  obtain ⟨G, hGf, -⟩ := f.exists_continuous_extension_norm_le_of_isNonarchimedean
    (IsNonarchimedean.smul_seminorm (p := normSeminorm K V)
      IsUltrametricDist.isNonarchimedean_norm cInv)
    (continuous_norm.const_smul cInv) hf_bound
  refine ⟨n, G, hn_mono, fun j ↦ ?_⟩
  let xj : Submodule.span K (Set.range fun i ↦ u (n i)) := ⟨u (n j), Submodule.subset_span ⟨j, rfl⟩⟩
  calc G (u (n j)) = f xj := hGf xj
    _ = g j (u (n j)) := hf_eq j xj (Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩)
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
  -- A nonzero-norm vector in an ultrapseudometric `K`-space forces `K` itself to be ultrametric.
  have : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b ↦ by
      have hv₀pos : 0 < ‖v₀‖ := (norm_nonneg v₀).lt_of_ne' hv₀
      have hle : ‖(a + b) • v₀‖ ≤ max ‖a • v₀‖ ‖b • v₀‖ :=
        (add_smul a b v₀).symm ▸ IsUltrametricDist.norm_add_le_max (a • v₀) (b • v₀)
      simp only [norm_smul, ← max_mul_of_nonneg _ _ (norm_nonneg v₀)] at hle
      exact le_of_mul_le_mul_right hle hv₀pos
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
