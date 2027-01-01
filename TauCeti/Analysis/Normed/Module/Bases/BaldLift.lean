/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Bases.ResidueBasis
public import TauCeti.Analysis.Normed.Ring.Bald
import TauCeti.LinearAlgebra.Span.IntegralDescent

/-!
# Lifting residue bases with coefficients in a bald subring

Let `K` be a complete ultrametric normed field, with residue field `k = K⁰ ⧸ K⁰⁰`, and let `V` be
a complete ultrametric normed `K`-space with an orthonormal basis `x`. Let `y` be a family in the
closed unit ball of `V`, and suppose that the coefficients `c μ ν` of the expansions
`y μ = ∑' ν, c μ ν • x ν` all lie in a bald subring `S` of `K` (`Subring.IsBald`). If the residues
of the `y μ` form a basis of the residue space of `V` over `k`, then `y` is an orthonormal basis of
`V` (`TauCeti.ResidueModule.isOrthonormalBasis_of_isBald`). This is Bosch's lifting theorem. The
valuation of `K` need not be discrete: baldness of the coefficients takes the place of
discreteness, under which every lift of a residue basis is an orthonormal basis
(`TauCeti.ResidueModule.isOrthonormalBasis_of_basis`).

The orthonormality of `y` is the independence of its residues. The content is the density of its
span, which is proved by successive approximation. Enlarge `S ∩ K⁰` to a closed subring `T` of the
closed unit ball in which every element of norm one is invertible, with the same norms
(`Subring.exists_le_isClosed_forall_inv_mem`); it is bald, with a bound `ε < 1` for its norms
below one. Reduction maps `T` onto a subfield `F` of `k`. The residues of the `y μ` lie in the
`F`-span of the residues of the `x ν`, and they span the residue space over `k`, so the residue
of each `x ν` is an `F`-combination of the residues of the `y μ`
(`TauCeti.mem_of_mem_span_of_mem_span_range`). Lifting the coefficients to `T` approximates `x ν`
by a combination of the `y μ` to within `ε`, with an error whose coefficients again lie in `T`.
Expanding in the basis `x` and iterating, every vector whose coefficients lie in `T`, in
particular every `x ν`, lies in the closure of the span of `y`.

## References

* S. Bosch, *Lectures on Formal and Rigid Geometry*, April 2008 preprint, SFB 478 Heft 378, §1.3,
  Theorem 6; the published book (Lecture Notes in Mathematics 2105, Springer, 2014) is numbered
  differently. There the basis `x` is countable; countability is not used here.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap

namespace TauCeti

namespace ResidueModule

variable {K V N M : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAddCommGroup V] [IsUltrametricDist V] [NormedSpace K V] [CompleteSpace V]

omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace V] in
/-- With an orthonormal basis, a vector of norm less than one has the norm of a scalar of norm
less than one. -/
private theorem exists_norm_le_norm_lt_one {x : N → V} (hx : IsOrthonormalBasis K x) {v : V}
    (hv : ‖v‖ < 1) : ∃ a : K, ‖v‖ ≤ ‖a‖ ∧ ‖a‖ < 1 := by
  obtain ⟨a, ha⟩ := hx.exists_norm_eq v
  exact ⟨a, ha.ge, ha ▸ hv⟩

omit [CompleteSpace K] in
/-- In a subring `T` of the closed unit ball in which every element of norm one is invertible, the
residue of each element is zero or invertible with inverse the residue of an element of `T`. -/
private theorem mk_eq_zero_or_exists_mul_eq_one {T : Subring K}
    (hTb : T ≤ Subring.unitClosedBall K) (hTinv : ∀ a ∈ T, ‖a‖ = 1 → a⁻¹ ∈ T) (a : T) :
    Ideal.Quotient.mk (unitBallIdeal K) (Subring.inclusion hTb a) = 0 ∨
      ∃ b : T, Ideal.Quotient.mk (unitBallIdeal K) (Subring.inclusion hTb b) *
        Ideal.Quotient.mk (unitBallIdeal K) (Subring.inclusion hTb a) = 1 := by
  rcases (Subring.mem_unitClosedBall.1 (hTb a.property)).lt_or_eq with ha | ha
  · exact .inl (Ideal.Quotient.eq_zero_iff_mem.2 (mem_unitBallIdeal.2 ha))
  · refine .inr ⟨⟨(a : K)⁻¹, hTinv a a.property ha⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _)]
    congr 1
    ext
    exact inv_mul_cancel₀ (norm_ne_zero_iff.1 (ha ▸ one_ne_zero))

section Coefficients

variable [TopologicalSpace N] [DiscreteTopology N] {x : N → V} (hx : IsOrthonormalBasis K x)
  (T : Subring K)

/-- The vectors whose coefficients in the orthonormal basis `x` lie in the subring `T`. -/
private def coeffSubgroup : AddSubgroup V where
  carrier := {v | ∀ ν, hx.repr v ν ∈ T}
  add_mem' hv hw ν := by simpa using T.add_mem (hv ν) (hw ν)
  zero_mem' ν := by simp
  neg_mem' hv ν := by simpa using T.neg_mem (hv ν)

private theorem mem_coeffSubgroup {v : V} : v ∈ coeffSubgroup hx T ↔ ∀ ν, hx.repr v ν ∈ T :=
  Iff.rfl

private theorem smul_mem_coeffSubgroup {a : K} (ha : a ∈ T) {v : V}
    (hv : v ∈ coeffSubgroup hx T) : a • v ∈ coeffSubgroup hx T := fun ν ↦ by
  simpa using T.mul_mem ha (hv ν)

private theorem apply_mem_coeffSubgroup (ν : N) : x ν ∈ coeffSubgroup hx T := fun ν' ↦ by
  classical
  rw [hx.repr_self, single_apply]
  split_ifs
  exacts [T.one_mem, T.zero_mem]

private theorem isClosed_coeffSubgroup (hT : IsClosed (T : Set K)) :
    IsClosed (coeffSubgroup hx T : Set V) := by
  have : (coeffSubgroup hx T : Set V) = ⋂ ν, (fun v ↦ hx.repr v ν) ⁻¹' T := by
    ext v
    simp only [SetLike.mem_coe, mem_coeffSubgroup, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isClosed_iInter fun ν ↦ hT.preimage <| by
    simpa only [Function.comp_def, evalCLM_apply] using
      (evalCLM K ν).continuous.comp hx.repr.continuous

/-- In a bald subring `T` with bound `ε` for its norms below one, a vector of norm less than one
with coefficients in `T` has norm at most `ε`. -/
private theorem norm_le_of_mem_coeffSubgroup {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a ∈ T, ‖a‖ < 1 → ‖a‖ ≤ ε) {v : V} (hv : v ∈ coeffSubgroup hx T) (hv1 : ‖v‖ < 1) :
    ‖v‖ ≤ ε := by
  rw [← hx.repr.norm_map] at hv1 ⊢
  exact (norm_le hε0).2 fun ν ↦ hε _ (hv ν) ((norm_coe_le_norm _ ν).trans_lt hv1)

variable {T}

/-- **Truncation.** If `T` is bald with bound `ε`, a vector with coefficients in `T` is within
distance less than one of a `T`-combination of finitely many `x ν`: keep the coefficients of norm
one. -/
private theorem exists_norm_sub_sum_smul_apply_lt_one {ε : ℝ} (hε1 : ε < 1)
    (hε : ∀ a ∈ T, ‖a‖ < 1 → ‖a‖ ≤ ε) {v : V} (hv : v ∈ coeffSubgroup hx T) :
    ∃ (s : Finset N) (a : N → K), (∀ ν, a ν ∈ T) ∧ ‖v - ∑ ν ∈ s, a ν • x ν‖ < 1 := by
  classical
  have hε0 : 0 ≤ ε := by simpa using hε 0 T.zero_mem (by simp)
  have hfin : {ν | ¬‖hx.repr v ν‖ < 1}.Finite := eventually_cofinite.1 <|
    (tendsto_zero_iff_norm_tendsto_zero.1 (hx.repr v).tendsto_cofinite).eventually_lt_const one_pos
  refine ⟨hfin.toFinset, fun ν ↦ hx.repr v ν, hv, ?_⟩
  rw [← hx.repr.norm_map, map_sub, map_sum]
  simp only [map_smul, hx.repr_self, smul_single_one]
  refine lt_of_le_of_lt ((norm_le hε0).2 fun ν ↦ ?_) hε1
  rw [_root_.sub_apply, sum_single_apply]
  split_ifs with h
  · simp [hε0]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    simpa using hε _ (hv ν) h

/-- **The residue step.** Let `T` be a subring of the closed unit ball, bald with bound `ε`, in
which every element of norm one is invertible. Let `y` be a family of the closed unit ball with
coefficients in `T`, whose residues span the residue space. Then each `x ν` is within distance
less than one of a `T`-combination of finitely many `y μ`. -/
private theorem exists_norm_sub_sum_smul_lt_one (hTb : T ≤ Subring.unitClosedBall K)
    (hTinv : ∀ a ∈ T, ‖a‖ = 1 → a⁻¹ ∈ T) {ε : ℝ} (hε1 : ε < 1)
    (hε : ∀ a ∈ T, ‖a‖ < 1 → ‖a‖ ≤ ε) {y : M → unitClosedBallSubmodule K V}
    (hyT : ∀ μ, (y μ : V) ∈ coeffSubgroup hx T)
    (hspan : Submodule.span (Subring.unitClosedBall K ⧸ unitBallIdeal K)
      (Set.range (mk ∘ y)) = ⊤) (ν : N) :
    ∃ (s : Finset M) (a : M → K), (∀ μ, a μ ∈ T) ∧ ‖x ν - ∑ μ ∈ s, a μ • (y μ : V)‖ < 1 := by
  classical
  let := Ideal.Quotient.field (unitBallIdeal K)
  have hV := fun v : V ↦ exists_norm_le_norm_lt_one (v := v) hx
  -- The reduction `φ : T → k` and its image, the subfield `F` of `k`.
  let φ : T →+* Subring.unitClosedBall K ⧸ unitBallIdeal K :=
    (Ideal.Quotient.mk _).comp (Subring.inclusion hTb)
  let F : Subfield (Subring.unitClosedBall K ⧸ unitBallIdeal K) :=
    { φ.range with
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        obtain h | ⟨b, hb⟩ := mk_eq_zero_or_exists_mul_eq_one hTb hTinv a
        · exact ⟨0, by rw [map_zero]; exact (inv_eq_zero.2 h).symm⟩
        · exact ⟨b, eq_inv_of_mul_eq_one_left hb⟩ }
  let xb (ν : N) : unitClosedBallSubmodule K V :=
    ⟨x ν, mem_unitClosedBallSubmodule.2 (hx.isOrthonormalFamily.norm_apply_eq_one ν).le⟩
  -- The residues of the `y μ` are `F`-combinations of those of the `x ν`, by truncation.
  have hres (μ : M) : mk (y μ) ∈ Submodule.span F (Set.range (mk ∘ xb)) := by
    obtain ⟨s, a, ha, hlt⟩ := exists_norm_sub_sum_smul_apply_lt_one hx hε1 hε (hyT μ)
    have hmk : mk (y μ) = mk (∑ ν ∈ s, Subring.inclusion hTb ⟨a ν, ha ν⟩ • xb ν) :=
      (mk_eq_mk_iff_of_exists_norm_le (hV _)).2 (by
        simpa only [xb, Submodule.coe_sum, Submodule.coe_smul, Subring.smul_def,
          Subring.coe_inclusion] using hlt)
    rw [hmk, mk_sum_smul]
    exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _
      (⟨φ ⟨a ν, ha ν⟩, ⟨_, rfl⟩⟩ : F) (Submodule.subset_span ⟨ν, rfl⟩)
  -- Descend from the `k`-span to the `F`-span of the residues of the `y μ`.
  obtain ⟨t, ht⟩ := (Algebra.linearMap F (Subring.unitClosedBall K ⧸ unitBallIdeal K))
    |>.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap F (Subring.unitClosedBall K ⧸ unitBallIdeal K)).injective)
  have hxF : mk (xb ν) ∈ Submodule.span F (Set.range (mk ∘ y)) :=
    mem_of_mem_span_of_mem_span_range
      (linearIndependent_mk_of_isOrthonormalFamily hx.isOrthonormalFamily) t
      (by simpa using LinearMap.congr_fun ht 1) (Submodule.span_le.2 (Set.range_subset_iff.2 hres))
      (Submodule.subset_span ⟨ν, rfl⟩) (by
        rw [Submodule.span_span_of_tower]
        simpa only [Function.comp_def] using hspan.ge (Submodule.mem_top (x := mk (xb ν))))
  -- Lift the `F`-coefficients to `T`.
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hxF
  choose b hb using fun μ ↦ (g μ).property
  refine ⟨g.support, fun μ ↦ b μ, fun μ ↦ (b μ).property, ?_⟩
  have hmk : mk (xb ν) = mk (∑ μ ∈ g.support, Subring.inclusion hTb (b μ) • y μ) := by
    rw [mk_sum_smul, ← hg, Finsupp.sum]
    exact Finset.sum_congr rfl fun μ _ ↦ congrArg (· • mk (y μ)) (hb μ).symm
  simpa only [xb, Submodule.coe_sum, Submodule.coe_smul, Subring.smul_def,
    Subring.coe_inclusion] using (mk_eq_mk_iff_of_exists_norm_le (hV _)).1 hmk

/-- **Successive approximation.** Let `T` be closed and let `W` be a closed subspace. If each
`x ν` is within `ε < 1` of an element `z ν` of `W`, with an error whose coefficients lie in `T`,
then every vector whose coefficients lie in `T` lies in `W`. -/
private theorem mem_of_mem_coeffSubgroup (hTc : IsClosed (T : Set K)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {W : Submodule K V} (hWc : IsClosed (W : Set V)) {z : N → V}
    (hzW : ∀ ν, z ν ∈ W) (hzC : ∀ ν, x ν - z ν ∈ coeffSubgroup hx T)
    (hzε : ∀ ν, ‖x ν - z ν‖ ≤ ε) {v : V} (hv : v ∈ coeffSubgroup hx T) : v ∈ W := by
  set C := coeffSubgroup hx T
  -- Every `w ∈ C` is within `ε * ‖w‖` of `W`, with an error in `C`: expand `w` in the basis `x`
  -- and replace each `x ν` by `z ν`.
  have hstep (w : V) (hw : w ∈ C) : ∃ w' ∈ W, w - w' ∈ C ∧ ‖w - w'‖ ≤ ε * ‖w‖ := by
    have hsum : Summable fun ν ↦ hx.repr w ν • z ν := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
        squeeze_zero_norm (fun ν ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1
          (hx.repr w).tendsto_cofinite)
      have hz1 : ‖z ν‖ ≤ 1 := by
        have := IsUltrametricDist.norm_add_le_max (x ν) (-(x ν - z ν))
        rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg,
          hx.isOrthonormalFamily.norm_apply_eq_one] at this
        exact this.trans (max_le le_rfl ((hzε ν).trans hε1.le))
      exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz1)
    have hdiff : HasSum (fun ν ↦ hx.repr w ν • (x ν - z ν)) (w - ∑' ν, hx.repr w ν • z ν) := by
      simpa only [smul_sub] using (hx.hasSum_repr_smul w).sub hsum.hasSum
    refine ⟨∑' ν, hx.repr w ν • z ν, tsum_mem hWc fun ν ↦ W.smul_mem _ (hzW ν), ?_, ?_⟩ <;>
      rw [← hdiff.tsum_eq]
    · exact tsum_mem (isClosed_coeffSubgroup hx T hTc) fun ν ↦ smul_mem_coeffSubgroup hx T (hw ν)
        (hzC ν)
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun ν ↦ ?_
      rw [norm_smul, mul_comm, ← hx.repr.norm_map w]
      exact mul_le_mul (hzε ν) (norm_coe_le_norm _ ν) (norm_nonneg _) hε0
  -- Iterating from `v`, the errors `u n` tend to zero and `v - u n ∈ W`.
  choose! f hfW hfC hfε using hstep
  let u (n : ℕ) : V := (fun w ↦ w - f w)^[n] v
  have hu (n : ℕ) : u n ∈ C ∧ v - u n ∈ W ∧ ‖u n‖ ≤ ε ^ n * ‖v‖ := by
    induction n with
    | zero => simp [u, hv, W.zero_mem]
    | succ n ih =>
      obtain ⟨hC, hW, hn⟩ := ih
      have hun : u (n + 1) = u n - f (u n) := Function.iterate_succ_apply' _ n v
      refine ⟨hun ▸ hfC _ hC, ?_, ?_⟩
      · rw [hun, sub_sub_eq_add_sub, add_sub_right_comm]
        exact W.add_mem hW (hfW _ hC)
      · rw [hun, pow_succ', mul_assoc]
        exact (hfε _ hC).trans (mul_le_mul_of_nonneg_left hn hε0)
  have hu0 : Tendsto u atTop (𝓝 0) := squeeze_zero_norm (fun n ↦ (hu n).2.2) <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).mul_const ‖v‖
  exact hWc.mem_of_tendsto (by simpa using tendsto_const_nhds.sub hu0)
    (Eventually.of_forall fun n ↦ (hu n).2.1)

end Coefficients

/-- **Bosch's lifting theorem.** Let `x` be an orthonormal basis of a complete ultrametric normed
space `V` over a complete ultrametric normed field `K`, and let `y` be a family of the closed unit
ball of `V` with expansions `y μ = ∑' ν, c μ ν • x ν` whose coefficients all lie in a bald subring
of `K`. If the residues of the `y μ` form a basis of the residue space of `V` over the residue
field of `K`, then `y` is an orthonormal basis of `V`. -/
theorem isOrthonormalBasis_of_isBald {x : N → V} (hx : IsOrthonormalBasis K x) {S : Subring K}
    (hS : S.IsBald) {y : M → unitClosedBallSubmodule K V} {c : M → N → K}
    (hc : ∀ μ ν, c μ ν ∈ S) (hy : ∀ μ, HasSum (fun ν ↦ c μ ν • x ν) (y μ))
    (hli : LinearIndependent (Subring.unitClosedBall K ⧸ unitBallIdeal K) (mk ∘ y))
    (hspan : Submodule.span (Subring.unitClosedBall K ⧸ unitBallIdeal K)
      (Set.range (mk ∘ y)) = ⊤) :
    IsOrthonormalBasis K fun μ ↦ (y μ : V) := by
  classical
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  refine ⟨(linearIndependent_mk_iff_of_forall_exists_norm_le
    fun _ ↦ exists_norm_le_norm_lt_one hx).1 hli, ?_⟩
  -- A closed bald subring `T ⊇ S ∩ K⁰` of the closed unit ball, with bound `ε` for its norms
  -- below one, in which every element of norm one is invertible.
  obtain ⟨T, hST, hTc, hTn, hTinv⟩ :=
    (S ⊓ Subring.unitClosedBall K).exists_le_isClosed_forall_inv_mem
  have hTb : T ≤ Subring.unitClosedBall K := fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := hTn a ha
    exact Subring.mem_unitClosedBall.2 (hab ▸ Subring.mem_unitClosedBall.1 (Subring.mem_inf.1 hb).2)
  obtain ⟨ε, hε1, hε⟩ :=
    Subring.isBald_def.1 ((hS.mono inf_le_left).of_forall_exists_norm_eq hTn)
  have hε0 : 0 ≤ ε := by simpa using hε 0 T.zero_mem (by simp)
  -- The coefficients of the `y μ` lie in `T`.
  have hyT (μ : M) : (y μ : V) ∈ coeffSubgroup hx T := fun ν ↦ by
    have hcy : ‖c μ ν‖ ≤ 1 := by
      rw [← hx.repr_apply_of_hasSum (hy μ) ν]
      exact (norm_coe_le_norm _ ν).trans
        ((hx.repr.norm_map _).trans_le (mem_unitClosedBallSubmodule.1 (y μ).property))
    rw [hx.repr_apply_of_hasSum (hy μ) ν]
    exact hST (Subring.mem_inf.2 ⟨hc μ ν, Subring.mem_unitClosedBall.2 hcy⟩)
  -- Each `x ν` is within `ε` of the span of the `y μ`, with an error whose coefficients lie in
  -- `T`; so every vector with coefficients in `T`, in particular every `x ν`, lies in its closure.
  set W := (Submodule.span K (Set.range fun μ ↦ (y μ : V))).topologicalClosure
  have happrox (ν : N) : ∃ z ∈ W, x ν - z ∈ coeffSubgroup hx T ∧ ‖x ν - z‖ ≤ ε := by
    obtain ⟨s, a, ha, hlt⟩ := exists_norm_sub_sum_smul_lt_one hx hTb hTinv hε1 hε hyT hspan ν
    have hmem : x ν - ∑ μ ∈ s, a μ • (y μ : V) ∈ coeffSubgroup hx T :=
      sub_mem (apply_mem_coeffSubgroup hx T ν)
        (sum_mem fun μ _ ↦ smul_mem_coeffSubgroup hx T (ha μ) (hyT μ))
    exact ⟨_, Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun μ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)), hmem,
      norm_le_of_mem_coeffSubgroup hx T hε0 hε hmem hlt⟩
  choose z hzW hzC hzε using happrox
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← Submodule.dense_iff_topologicalClosure_eq_top.1 hx.dense_span]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 <| Set.range_subset_iff.2
    fun ν ↦ mem_of_mem_coeffSubgroup hx hTc hε0 hε1 (Submodule.isClosed_topologicalClosure _) hzW
      hzC hzε (apply_mem_coeffSubgroup hx T ν)) (Submodule.isClosed_topologicalClosure _)

end ResidueModule

end TauCeti
