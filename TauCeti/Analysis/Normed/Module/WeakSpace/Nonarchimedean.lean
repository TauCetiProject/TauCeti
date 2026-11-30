/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Topology.MetricSpace.SphericallyComplete
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.Normed.Module.Seminorm.Nonarchimedean
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.MetricSpace.Ultra.SeparationQuotient

/-!
# The nonarchimedean Schur property for ultrametric seminormed spaces

Over a spherically complete ultrametric nontrivially normed field `K`, every weakly convergent
sequence in an ultrapseudometric seminormed `K`-space converges in the original topology:
a sequence `u : ℕ → V` converges to `x` if and only if `f (u n) → f x` for every continuous
linear functional `f : StrongDual K V`
(`TauCeti.tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete`), equivalently if and only
if `toWeakSpace K V (u n) → toWeakSpace K V x`
(`TauCeti.tendsto_toWeakSpace_iff_of_sphericallyComplete`).

The proof passes to `SeparationQuotient V` to make the space normed, and then uses a gliding-hump
construction. If a weakly null sequence stays bounded away from `0` by `c > 0`, contractive
projections onto finite-dimensional subspaces (coming from spherical completeness of `K`) keep the
distance of later terms to the span of earlier chosen terms bounded below by `c`. Exact
norm-preserving Hahn–Banach separation then modifies a sequence of dual functionals of norm at
most `c⁻¹` inductively so that they agree and take the value `1` on all earlier terms, and a final
Hahn–Banach extension yields a single continuous functional taking the value `1` on the extracted
subsequence, contradicting weak nullity.

## Main results

* `TauCeti.tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete`: over a spherically
  complete ultrametric field, sequential convergence in an ultrapseudometric seminormed space is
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

private theorem le_infDist_of_proj_norm_le {K V : Type*} [NormedField K]
    [SeminormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {F : Submodule K V} (P : V →L[K] F) (hPF : ∀ y : F, P y = y)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) {v : V} {c : ℝ} (hv : c ≤ ‖v‖) (hPv : ‖(P v : V)‖ < c) :
    c ≤ Metric.infDist v (F : Set V) := by
  have hne : ‖v‖ ≠ ‖-(P v : V)‖ := by
    rw [norm_neg]
    exact (hPv.trans_le hv).ne'
  have hdiff_norm : ‖v - (P v : V)‖ = ‖v‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg,
      max_eq_left (hPv.le.trans hv)]
  refine hv.trans (hdiff_norm.symm.trans_le (Metric.le_infDist ⟨0, F.zero_mem⟩ |>.2 fun z hz ↦ ?_))
  have hPz : (P (v - z) : V) = P v - z := by
    have hsub : P (v - z) = P v - ⟨z, hz⟩ := by rw [map_sub, hPF ⟨z, hz⟩]
    exact congrArg Subtype.val hsub
  have hrew : v - (P v : V) = (v - z) - (P (v - z) : V) := by
    rw [hPz]
    abel
  rw [hrew, dist_eq_norm, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max (v - z) (-(P (v - z) : V))).trans
    (max_le le_rfl (by rw [norm_neg]; exact hP (v - z)))

private structure GlidingState (K V : Type*) [NontriviallyNormedField K]
    [SeminormedAddCommGroup V] [NormedSpace K V] (u : ℕ → V) (c : ℝ) (k : ℕ) where
  idx : Fin (k + 1) → ℕ
  strictMono : StrictMono idx
  g : StrongDual K V
  norm_le : ‖g‖ ≤ c⁻¹
  eval_one : ∀ j : Fin (k + 1), g (u (idx j)) = 1

private theorem exists_next_glidingState {K V : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) {k : ℕ}
    (st : GlidingState K V u c k) :
    ∃ st' : GlidingState K V u c (k + 1), ∀ j : Fin (k + 1), st'.idx j.castSucc = st.idx j := by
  have : CompleteSpace K := SphericallyCompleteSpace.completeSpace K
  let F : Submodule K V := Submodule.span K (Set.range fun j : Fin (k + 1) ↦ u (st.idx j))
  have : FiniteDimensional K F := FiniteDimensional.span_of_finite K (Set.finite_range _)
  obtain ⟨P, hPF, hP1⟩ := F.exists_proj_norm_le_one_of_finiteDimensional_of_sphericallyComplete
  have hP (x : V) : ‖P x‖ ≤ ‖x‖ :=
    (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hP1)
  let e : F ≃L[K] (Module.Basis.ofVectorSpaceIndex K F → K) :=
    (Module.Basis.ofVectorSpace K F).equivFun.toContinuousLinearEquiv
  have hPu : Tendsto (fun m ↦ P (u m)) atTop (𝓝 0) := by
    have he : Tendsto (fun m ↦ e (P (u m))) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i ↦ by
      simpa using hu (((LinearMap.proj (R := K) i).comp e.toLinearMap).toContinuousLinearMap.comp P)
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
      (e.symm.continuous.tendsto 0).comp he
  have hev : ∀ᶠ m in atTop, st.idx (Fin.last k) < m ∧ ‖st.g (u m)‖ < 1 ∧ ‖(P (u m) : V)‖ < c :=
    (eventually_gt_atTop (st.idx (Fin.last k))).and
      (((hu st.g).norm.eventually (gt_mem_nhds (by simp))).and
        ((hPu.norm).eventually (gt_mem_nhds (by simpa using hc))))
  obtain ⟨m, hcm, hm_lt, hgm, hPm⟩ := (hfreq.and_eventually hev).exists
  have hinf : c ≤ Metric.infDist (u m) (F : Set V) := le_infDist_of_proj_norm_le P hPF hP hcm hPm
  have hv : u m ∉ closure (F : Set V) :=
    (Metric.infDist_pos_iff_notMem_closure ⟨0, F.zero_mem⟩).2 (hc.trans_le hinf)
  obtain ⟨h, hhF, hhm, hhnorm⟩ := F.exists_strongDual_eq_zero_apply_eq_one_norm_eq_inv_infDist hv
  have hh_le : ‖h‖ ≤ c⁻¹ := hhnorm.symm ▸ inv_anti₀ hc hinf
  have hcoeff_norm : ‖1 - st.g (u m)‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_one, norm_neg]; exact hgm.ne'), norm_one, norm_neg, max_eq_left hgm.le]
  let g' : StrongDual K V := st.g + (1 - st.g (u m)) • h
  have hg'_norm : ‖g'‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound g' (inv_nonneg.2 hc.le) fun x ↦ ?_
    rw [add_apply, smul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (st.g.le_opNorm x).trans (mul_le_mul_of_nonneg_right st.norm_le (norm_nonneg x))
    · rw [norm_smul, hcoeff_norm, one_mul]
      exact (h.le_opNorm x).trans (mul_le_mul_of_nonneg_right hh_le (norm_nonneg x))
  let idx' : Fin (k + 2) → ℕ := Fin.snoc st.idx m
  have hmono' : StrictMono idx' := fun a b hab ↦ by
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hab)
    rcases b.eq_castSucc_or_eq_last with ⟨b, rfl⟩ | rfl
    · simpa [idx'] using st.strictMono (by simpa using hab)
    · simpa [idx'] using (st.strictMono.monotone (Fin.le_last a)).trans_lt hm_lt
  have heval' : ∀ j : Fin (k + 2), g' (u (idx' j)) = 1 := Fin.lastCases (by simp [idx', g', hhm])
    fun j' ↦ by simp [idx', g', hhF _ (Submodule.subset_span ⟨j', rfl⟩), st.eval_one j']
  exact ⟨⟨idx', hmono', g', hg'_norm, heval'⟩, fun j ↦ by simp [idx']⟩

private theorem exists_glidingFamily {K V : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) :
    ∃ (n : ℕ → ℕ) (g : ℕ → StrongDual K V),
      StrictMono n ∧ (∀ k, ‖g k‖ ≤ c⁻¹) ∧ (∀ k j, j ≤ k → g k (u (n j)) = 1) := by
  classical
  have hbase : Nonempty (GlidingState K V u c 0) := by
    obtain ⟨n₀, hn₀⟩ := hfreq.exists
    obtain ⟨g₀, hg₀_apply, hg₀_norm⟩ :=
      exists_strongDual_apply_eq_one_norm_eq_inv K (hc.trans_le hn₀).ne'
    exact ⟨⟨fun _ ↦ n₀, fun a b hab ↦ absurd hab (by omega), g₀,
      hg₀_norm.symm ▸ inv_anti₀ hc hn₀, fun _ ↦ hg₀_apply⟩⟩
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

private theorem exists_strongDual_subseq_apply_eq_one {K V : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [SphericallyCompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {u : ℕ → V} (hu : ∀ f : StrongDual K V, Tendsto (fun m ↦ f (u m)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ m in atTop, c ≤ ‖u m‖) :
    ∃ (n : ℕ → ℕ) (G : StrongDual K V), StrictMono n ∧ ∀ j, G (u (n j)) = 1 := by
  classical
  obtain ⟨n, g, hn_mono, hg_norm, hg_one⟩ := exists_glidingFamily hu hc hfreq
  let U : Submodule K V := Submodule.span K (Set.range fun j ↦ u (n j))
  have hx_span (x : U) : ∃ k : ℕ, (x : V) ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic k) := by
    obtain ⟨d, hd_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 x.property
    refine ⟨d.support.sup id, ?_⟩
    rw [← hd_eq, Finsupp.sum]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, Set.mem_Iic.2 (Finset.le_sup (f := id) hj), rfl⟩)
  have hg_agree {k m : ℕ} {x : V}
      (hk : x ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic k)) (hkm : k ≤ m) :
      g k x = g m x := by
    refine LinearMap.eqOn_span (s := (fun j ↦ u (n j)) '' Set.Iic k) ?_ hk
    rintro y ⟨j, hj, rfl⟩
    exact (hg_one k j hj).trans (hg_one m j (hj.trans hkm)).symm
  have hg_indep {k m : ℕ} {x : V}
      (hk : x ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic k))
      (hm : x ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic m)) : g k x = g m x :=
    (hg_agree hk (le_max_left k m)).trans (hg_agree hm (le_max_right k m)).symm
  let kOf (x : U) : ℕ := (hx_span x).choose
  have hkOf (x : U) : (x : V) ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic (kOf x)) :=
    (hx_span x).choose_spec
  let f : U →ₗ[K] K :=
    { toFun x := g (kOf x) x
      map_add' x y := by
        let M := max (kOf x) (kOf y)
        have hxM : (x : V) ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic M) :=
          Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (le_max_left _ _))) (hkOf x)
        have hyM : (y : V) ∈ Submodule.span K ((fun j ↦ u (n j)) '' Set.Iic M) :=
          Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (le_max_right _ _))) (hkOf y)
        rw [hg_indep (hkOf (x + y)) (Submodule.add_mem _ hxM hyM), Submodule.coe_add, map_add,
          hg_indep hxM (hkOf x), hg_indep hyM (hkOf y)]
      map_smul' a x := by
        rw [hg_indep (hkOf (a • x)) (Submodule.smul_mem _ a (hkOf x)), Submodule.coe_smul,
          map_smul, RingHom.id_apply] }
  let cInv : NNReal := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  have hf_bound (x : U) : ‖f x‖ ≤ (cInv • normSeminorm K V) x :=
    ((g (kOf x)).le_opNorm (x : V)).trans (mul_le_mul_of_nonneg_right (hg_norm _) (norm_nonneg _))
  obtain ⟨G, hGf, -⟩ := f.exists_continuous_extension_norm_le_of_isNonarchimedean
    (IsNonarchimedean.smul_seminorm (p := normSeminorm K V)
      IsUltrametricDist.isNonarchimedean_norm cInv)
    (continuous_norm.const_smul cInv) hf_bound
  refine ⟨n, G, hn_mono, fun j ↦ ?_⟩
  let xj : U := ⟨u (n j), Submodule.subset_span ⟨j, rfl⟩⟩
  calc G (u (n j)) = f xj := hGf xj
    _ = g j (u (n j)) := hg_indep (hkOf xj) (Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩)
    _ = 1 := hg_one j j le_rfl

private theorem tendsto_zero_of_forall_strongDual_tendsto_normed {K V : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [SphericallyCompleteSpace K]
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

variable {K V : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [SphericallyCompleteSpace K]
  [SeminormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

/-- **Nonarchimedean Schur property** for ultrapseudometric seminormed spaces: over a spherically
complete ultrametric field, a sequence converges in norm (or seminorm) if and only if every
continuous linear functional converges along it. -/
theorem tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete {u : ℕ → V} {x : V} :
    Tendsto u atTop (𝓝 x) ↔ ∀ f : StrongDual K V, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
  refine ⟨fun h f ↦ (f.continuous.tendsto x).comp h, fun h ↦ ?_⟩
  let q : V →L[K] SeparationQuotient V :=
    { toLinearMap :=
        { toFun := SeparationQuotient.mk
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := SeparationQuotient.continuous_mk }
  have hq : ∀ f : StrongDual K (SeparationQuotient V),
      Tendsto (fun n ↦ f (q (u n - x))) atTop (𝓝 0) := fun f ↦ by
    have hf := ((h (f.comp q)).sub_const (f (q x)))
    simpa [q, map_sub, sub_self] using hf
  have hlim := tendsto_zero_of_forall_strongDual_tendsto_normed hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq_norm (y : V) : ‖q y‖ = ‖y‖ := SeparationQuotient.norm_mk y
  simpa only [hq_norm, norm_zero] using hlim.norm

/-- Over a spherically complete ultrametric field, a sequence in an ultrapseudometric seminormed
space converges weakly in `WeakSpace K V` if and only if it converges in the original topology. -/
theorem tendsto_toWeakSpace_iff_of_sphericallyComplete {u : ℕ → V} {x : V} :
    Tendsto (fun n ↦ toWeakSpace K V (u n)) atTop (𝓝 (toWeakSpace K V x)) ↔
      Tendsto u atTop (𝓝 x) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.trans
    tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete.symm

end Schur

end TauCeti
