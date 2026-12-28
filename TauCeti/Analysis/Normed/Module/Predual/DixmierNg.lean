/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Predual.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# The Dixmier–Ng theorem

Let `S` be a set of functionals on a normed space `V` over `ℝ` or `ℂ` that separates the points of
`V`. If the closed unit ball of `V` is compact for pointwise convergence on `S`, then the closed
span of `S` is a predual of `V` (`Submodule.isPredual_topologicalClosure_span`). Conversely, the
closed balls of a space with a predual `P` are compact for pointwise convergence on `P`
(`Submodule.IsPredual.isCompact_image_closedBall`), so this characterizes preduals among the
closed subspaces of the dual (`Submodule.isPredual_iff_isCompact`).

A predual `P` contains exactly the functionals that are weak-* continuous at `0` on the unit ball of
`V` (`Submodule.IsPredual.mem_iff_tendsto`).

## References

* J. Dixmier, *Sur un théorème de Banach*, Duke Math. J. 15 (1948), 1057–1071.
* K.-F. Ng, *On a theorem of Dixmier*, Math. Scand. 29 (1971), 279–280.
-/

public section

noncomputable section

open Filter Metric NormedSpace Pointwise Topology

namespace Submodule

/-- **The Banach–Alaoglu theorem** in the space of functions: closed balls of a dual space are
compact for pointwise convergence. -/
private theorem isCompact_image_coe_closedBall {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (r : ℝ) :
    IsCompact ((fun (Φ : StrongDual 𝕜 E) x => Φ x) '' closedBall 0 r) := by
  convert (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := E) 0 r).image WeakDual.coeFn_continuous
    using 1
  ext f
  exact ⟨fun ⟨Φ, h, hf⟩ => ⟨StrongDual.toWeakDual Φ, h, hf⟩,
    fun ⟨Φ, h, hf⟩ => ⟨WeakDual.toStrongDual Φ, h, hf⟩⟩

/-- The closed balls of a normed space with a predual `P` are compact for pointwise convergence on
`P`. -/
theorem IsPredual.isCompact_image_closedBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {P : Submodule 𝕜 (StrongDual 𝕜 V)} (hP : IsPredual P) (r : ℝ) :
    IsCompact ((fun v (φ : P) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 r) := by
  have h := isCompact_image_coe_closedBall (𝕜 := 𝕜) (E := P) r
  have he := hP.linearIsometryEquiv.image_closedBall 0 r
  rw [LinearIsometryEquiv.map_zero] at he
  rw [← he, Set.image_image] at h
  simpa only [linearIsometryEquiv_apply] using h

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Goldstine's theorem for functionals: a member `Φ` of the bidual is a limit, on all functionals,
of vectors of norm at most `r` if `‖Φ‖ ≤ r`. -/
private theorem exists_neBot_forall_tendsto (Φ : StrongDual 𝕜 (StrongDual 𝕜 V)) {r : ℝ}
    (hr : ‖Φ‖ ≤ r) : ∃ l : Filter V, l.NeBot ∧ (∀ᶠ v in l, ‖v‖ ≤ r) ∧
      ∀ φ : StrongDual 𝕜 V, Tendsto φ l (𝓝 (Φ φ)) := by
  refine Φ.exists_neBot_eventually_norm_le_and_forall_tendsto (fun φ => φ) Φ (fun φ f => ?_) hr
  have : f.comp φ = f 1 • φ := by
    ext v
    simpa [mul_comm] using f.map_smul (φ v) 1
  rw [this, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- **The Dixmier–Ng theorem.** If the functionals in `S` separate the points of `V`, and the closed
unit ball of `V` is compact for pointwise convergence on `S`, then the closed span of `S` is a
predual of `V`. -/
theorem isPredual_topologicalClosure_span {S : Set (StrongDual 𝕜 V)}
    (hS : ∀ v, (∀ φ ∈ S, φ v = 0) → v = 0)
    (h : IsCompact ((fun v (φ : S) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 1)) :
    IsPredual (span 𝕜 S).topologicalClosure := by
  set P := (span 𝕜 S).topologicalClosure
  have hSP : S ⊆ P := subset_span.trans (le_topologicalClosure _)
  -- Each functional `Φ` on `P` is evaluation at a vector of norm at most `‖Φ‖`.
  have key (Φ : P.SubspaceDual) : ∃ w, ‖w‖ ≤ ‖Φ‖ ∧ evalOn P w = Φ := by
    obtain ⟨Ψ, hΨ, hn⟩ := exists_extension_norm_eq P Φ
    obtain ⟨l, _, hl, ht⟩ := exists_neBot_forall_tendsto Ψ le_rfl
    have hc : IsCompact ((fun v (φ : S) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 ‖Ψ‖) := by
      have hb : closedBall (0 : V) ‖Ψ‖ = (‖Ψ‖ : 𝕜) • closedBall (0 : V) 1 := by
        simp [smul_unitClosedBall]
      convert h.image (continuous_const_smul (‖Ψ‖ : 𝕜)) using 1
      rw [hb, ← Set.image_smul, Set.image_image, Set.image_image]
      simp only [map_smul]
      rfl
    obtain ⟨_, ⟨w, hw, rfl⟩, hwl⟩ := hc.exists_mapClusterPt
      (tendsto_principal.2 <| hl.mono fun v hv => ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)
    have hle : P ≤ LinearMap.ker (Ψ - inclusionInDoubleDual 𝕜 V w).toLinearMap := by
      refine topologicalClosure_minimal _ (span_le.2 fun φ hφ => ?_)
        (ContinuousLinearMap.isClosed_ker (Ψ - inclusionInDoubleDual 𝕜 V w))
      have := hwl.continuousAt_comp (continuous_apply (⟨φ, hφ⟩ : S)).continuousAt
      have : (𝓝 (φ w) ⊓ 𝓝 (Ψ φ)).NeBot := this.neBot.mono (inf_le_inf_left _ (ht φ))
      exact sub_eq_zero.2 (eq_of_nhds_neBot this).symm
    exact ⟨w, (mem_closedBall_zero_iff.1 hw).trans hn.le, ContinuousLinearMap.ext fun φ =>
      (evalOn_apply P w φ).trans ((sub_eq_zero.1 (hle φ.property)).symm.trans (hΨ φ))⟩
  refine ⟨isClosed_topologicalClosure _, fun v => (norm_evalOn_le P v).antisymm ?_,
    fun Φ => have ⟨w, _, hw⟩ := key Φ; ⟨w, hw⟩⟩
  obtain ⟨w, hw, hwv⟩ := key (evalOn P v)
  have hv : v - w = 0 := hS _ fun φ hφ => by
    have := DFunLike.congr_fun hwv ⟨φ, hSP hφ⟩
    rw [evalOn_apply, evalOn_apply] at this
    rw [map_sub, this, sub_self]
  exact (congrArg norm (sub_eq_zero.1 hv)).trans_le hw

/-- A subspace `P` of the dual of `V` is a predual of `V` exactly when it is closed, separates the
points of `V`, and the closed unit ball of `V` is compact for pointwise convergence on `P`. -/
theorem isPredual_iff_isCompact {P : Submodule 𝕜 (StrongDual 𝕜 V)} :
    IsPredual P ↔ IsClosed (P : Set (StrongDual 𝕜 V)) ∧ (∀ v, (∀ φ ∈ P, φ v = 0) → v = 0) ∧
      IsCompact ((fun v (φ : P) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 1) := by
  refine ⟨fun hP => ⟨hP.isClosed, fun v hv => hP.eq_of_forall_mem_apply_eq (by simpa using hv),
    hP.isCompact_image_closedBall 1⟩, fun ⟨hc, hs, h⟩ => ?_⟩
  have := isPredual_topologicalClosure_span (S := (P : Set (StrongDual 𝕜 V))) hs h
  rwa [span_eq, hc.submodule_topologicalClosure_eq] at this

/-- A functional belongs to a predual `P` of `V` exactly when it is weak-* continuous at `0` on the
unit ball of `V`: it tends to `0` along every filter on the ball along which all members of `P`
do. -/
theorem IsPredual.mem_iff_tendsto {P : Submodule 𝕜 (StrongDual 𝕜 V)} (hP : IsPredual P)
    {ψ : StrongDual 𝕜 V} : ψ ∈ P ↔ ∀ l : Filter V, (∀ᶠ v in l, ‖v‖ ≤ 1) →
      (∀ φ ∈ P, Tendsto φ l (𝓝 0)) → Tendsto ψ l (𝓝 0) := by
  refine ⟨fun hψ l _ h => h ψ hψ, fun h => ?_⟩
  -- Otherwise separate `ψ` from `P` in the bidual, and approximate by Goldstine's theorem.
  by_contra hψ
  have := hP.isClosed
  obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' (E := StrongDual 𝕜 V ⧸ P) 𝕜 (P.mkQ ψ)
  have hΦ : ‖g.comp P.mkQL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      simpa using (g.le_of_opNorm_le hg1 _).trans
        ((one_mul _).trans_le (Submodule.Quotient.norm_mk_le P φ))
  obtain ⟨l, _, hl, ht⟩ := exists_neBot_forall_tendsto (g.comp P.mkQL) hΦ
  have h0 : g (P.mkQ ψ) = 0 := tendsto_nhds_unique (ht ψ) <| h l hl fun φ hφ => by
    have : P.mkQ φ = 0 := (Quotient.mk_eq_zero P).2 hφ
    simpa [this] using ht φ
  rw [hg, RCLike.ofReal_eq_zero] at h0
  exact hψ ((Quotient.mk_eq_zero P).1 (norm_eq_zero (E := StrongDual 𝕜 V ⧸ P).1 h0))

end Submodule
