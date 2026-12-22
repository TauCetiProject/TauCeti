/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage

/-!
# Re-expansion and transitions between the analytic stages of `ℤ_pⁿ`

A function analytic on the polydisc `a + pʰℤ_pᶥ` is again analytic on each of the smaller
polydiscs `a' + p^(h+1)ℤ_pᶥ` it contains. In the polydisc coordinates the passage is affine,
coordinate by coordinate: `wᵢ = bᵢ + p vᵢ` with `bᵢ = ⌊a'ᵢ.val / pʰ⌋`. Substituting it into the
power series `∑ₙ wⁿ • c(a, n)` and collecting the monomials `vʲ` re-expands the series around the
smaller polydisc. This file builds these re-expansions, and from them the transitions
`LA_h(ℤ_pᶥ, E) → LA_{h+1}(ℤ_pᶥ, E)` between the analytic stages `TauCeti.MvAnalyticStage`. They
are the several-variable counterparts of `TauCeti.AnalyticStage.transition`, and make the stages a
directed system whose direct limit is the space of locally analytic functions on `ℤ_pᶥ`.

* On the level of coefficients, `TauCeti.MvAnalyticStage.reexpand s t c` is the coefficient family
  of `∑ₙ (s + t v)ⁿ • cₙ` in the monomials `vʲ`, with `(s + t v)ⁿ = ∏ᵢ (sᵢ + tᵢ vᵢ) ^ nᵢ`. Its
  coefficient `∏ᵢ (nᵢ choose jᵢ) sᵢ^(nᵢ - jᵢ) tᵢ^jᵢ` is
  `TauCeti.MvAnalyticStage.reexpandScalar`, a product of the one-variable scalars
  `TauCeti.AnalyticStage.reexpandScalar`. Summing the re-expanded series at `w` gives the original
  series at `s + t w` (`TauCeti.MvAnalyticStage.hasSum_prod_pow_smul_reexpand`); the proof
  exchanges the order of a double sum, which converges because the coefficients tend to zero and
  the re-expansion scalars are `p`-adic integers.
* On the level of stages, `TauCeti.polydiscReexpand S σ s t` pulls a family of restricted power
  series on the polydisc charts `T` back along a map sending the chart `b` of `T'` affinely into
  the chart `σ b`, by `w ↦ s b + t b w`. It is a continuous linear map that does not increase the
  Gauss norm, and its realization is the realization of the original family at the affine image
  (`TauCeti.polydiscEval_polydiscReexpand`).
* `TauCeti.MvAnalyticStage.transition` is the pullback along the inclusion of the polydiscs of
  level `h + 1` into those of level `h`, and `TauCeti.MvAnalyticStage.transitionLE` composes
  adjacent transitions. They preserve the evaluated function (`eval_transition`,
  `eval_transitionLE`), do not increase norms, and are injective when multiplication by `p` on `E`
  is.

## Main definitions

* `TauCeti.MvAnalyticStage.reexpand`: re-expansion of a coefficient family along an affine
  substitution.
* `TauCeti.polydiscReexpand`: the pullback of a polydisc stage along affine chart maps.
* `TauCeti.MvAnalyticStage.transition`, `TauCeti.MvAnalyticStage.transitionLE`: the transitions
  between the analytic stages of `ℤ_pᶥ`.

## Main results

* `TauCeti.MvAnalyticStage.hasSum_prod_pow_smul_reexpand`: summing a re-expansion.
* `TauCeti.polydiscEval_polydiscReexpand`: the realization of a pullback.
* `TauCeti.MvAnalyticStage.eval_transitionLE`: transitions preserve the evaluated function.
* `TauCeti.MvAnalyticStage.transitionLE_injective`: transitions are injective for `p`-regular
  coefficients.
* `TauCeti.MvAnalyticStage.instDirectedSystemTransitionLE`: the stages form a directed system.

## References

* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7, proof of Theorem 7.4.
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §§5–6.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

/-! ### Re-expansion of coefficient families -/

namespace MvAnalyticStage

section Reexpansion

variable {ι : Type*} [Fintype ι]

/-- The coefficient `∏ᵢ (nᵢ choose jᵢ) sᵢ^(nᵢ - jᵢ) tᵢ^jᵢ` of the monomial `vʲ = ∏ᵢ vᵢ ^ jᵢ` in
`∏ᵢ (sᵢ + tᵢ vᵢ) ^ nᵢ`. -/
noncomputable def reexpandScalar (s t : ι → ℤ_[p]) (n j : ι → ℕ) : ℤ_[p] :=
  ∏ i, AnalyticStage.reexpandScalar (s i) (t i) (n i) (j i)

/-- The re-expansion scalar in several variables is the product of the one-variable ones. -/
theorem reexpandScalar_def (s t : ι → ℤ_[p]) (n j : ι → ℕ) :
    reexpandScalar s t n j = ∏ i, AnalyticStage.reexpandScalar (s i) (t i) (n i) (j i) := by
  rw [reexpandScalar]

/-- The re-expansion scalar vanishes unless `j ≤ n`: `(s + t v)ⁿ` has no monomial `vʲ` of larger
degree in some variable. -/
theorem reexpandScalar_eq_zero_of_not_le (s t : ι → ℤ_[p]) {n j : ι → ℕ} (hjn : ¬j ≤ n) :
    reexpandScalar s t n j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, n i < j i := by simpa [Pi.le_def] using hjn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (AnalyticStage.reexpandScalar_of_lt _ _ hi)

/-- The re-expansion scalar of the monomial `vʲ` has norm at most `∏ᵢ ‖tᵢ‖ ^ jᵢ`. -/
theorem norm_reexpandScalar_le (s t : ι → ℤ_[p]) (n j : ι → ℕ) :
    ‖reexpandScalar s t n j‖ ≤ ∏ i, ‖t i‖ ^ j i := by
  rw [reexpandScalar, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
    AnalyticStage.norm_reexpandScalar_le _ _ _ _

/-- The binomial theorem in re-expansion scalars: summing `wʲ` against the re-expansion scalars of
degree `n` gives `∏ᵢ (sᵢ + tᵢ wᵢ) ^ nᵢ`. Only the finitely many `j ≤ n` contribute. -/
theorem hasSum_prod_pow_mul_reexpandScalar (s t w : ι → ℤ_[p]) (n : ι → ℕ) :
    HasSum (fun j ↦ (∏ i, w i ^ j i) * reexpandScalar s t n j) (∏ i, (s i + t i * w i) ^ n i) := by
  classical
  have hfin : ∏ i, (s i + t i * w i) ^ n i =
      ∑ j ∈ Fintype.piFinset fun i ↦ Finset.range (n i + 1),
        (∏ i, w i ^ j i) * reexpandScalar s t n j := by
    simp_rw [← AnalyticStage.sum_pow_mul_reexpandScalar, Finset.prod_univ_sum, reexpandScalar_def,
      ← Finset.prod_mul_distrib]
  rw [hfin]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [reexpandScalar_eq_zero_of_not_le, mul_zero]
  exact fun hjn ↦ hj (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hjn i)))

section Coefficients

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℤ_[p] E]

/-- The coefficients `∑ₙ (∏ᵢ (nᵢ choose jᵢ) sᵢ^(nᵢ - jᵢ) tᵢ^jᵢ) • cₙ` of the series
`∑ₙ (s + t v)ⁿ • cₙ` in the monomials `vʲ`, where `(s + t v)ⁿ = ∏ᵢ (sᵢ + tᵢ vᵢ) ^ nᵢ`. -/
noncomputable def reexpand (s t : ι → ℤ_[p]) (c : (ι → ℕ) → E) (j : ι → ℕ) : E :=
  ∑' n, reexpandScalar s t n j • c n

/-- A re-expanded coefficient as a sum over the original coefficients. -/
theorem reexpand_def (s t : ι → ℤ_[p]) (c : (ι → ℕ) → E) (j : ι → ℕ) :
    reexpand s t c j = ∑' n, reexpandScalar s t n j • c n := by
  rw [reexpand]

end Coefficients

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E]

/-- For coefficients tending to zero, the series defining a re-expanded coefficient converges. -/
theorem hasSum_reexpand [CompleteSpace E] (s t : ι → ℤ_[p]) {c : (ι → ℕ) → E}
    (hc : Tendsto c cofinite (𝓝 0)) (j : ι → ℕ) :
    HasSum (fun n ↦ reexpandScalar s t n j • c n) (reexpand s t c j) :=
  (summable_smul_of_tendsto_of_norm_le_one hc fun _ ↦ PadicInt.norm_le_one _).hasSum

/-- The coefficient of `vʲ` in a re-expansion is bounded by any bound on the coefficients `cₙ`
with `j ≤ n`: only these contribute, with scalars of norm at most `1`. -/
theorem norm_reexpand_le (s t : ι → ℤ_[p]) {c : (ι → ℕ) → E} {C : ℝ} (hC : 0 ≤ C) {j : ι → ℕ}
    (hc : ∀ n, j ≤ n → ‖c n‖ ≤ C) : ‖reexpand s t c j‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun n ↦ by
    by_cases hjn : j ≤ n
    · exact (PadicInt.norm_smul_le_norm _ _).trans (hc n hjn)
    · simpa [reexpandScalar_eq_zero_of_not_le s t hjn] using hC

variable [CompleteSpace E]

/-- **Summing a re-expansion.** For coefficients tending to zero, summing the re-expanded series
`∑ⱼ wʲ • reexpand s t c j` at `w` gives the original series `∑ₙ (s + t w)ⁿ • cₙ`. -/
theorem hasSum_prod_pow_smul_reexpand (s t : ι → ℤ_[p]) {c : (ι → ℕ) → E}
    (hc : Tendsto c cofinite (𝓝 0)) (w : ι → ℤ_[p]) :
    HasSum (fun j ↦ (∏ i, w i ^ j i) • reexpand s t c j)
      (∑' n, (∏ i, (s i + t i * w i) ^ n i) • c n) := by
  -- The double series `∑_{(j, n)} (wʲ R(n, j)) • cₙ`, whose term vanishes unless `j ≤ n`.
  set F : (ι → ℕ) × (ι → ℕ) → E := fun x ↦
    ((∏ i, w i ^ x.1 i) * reexpandScalar s t x.2 x.1) • c x.2
  have hF : Tendsto F cofinite (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    have hc' := NormedAddGroup.tendsto_nhds_zero.mp hc ε hε
    rw [eventually_cofinite] at hc' ⊢
    refine (hc'.biUnion fun n _ ↦ (Set.Finite.pi fun i ↦ Set.finite_Iic (n i)).prod
      (Set.finite_singleton n)).subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, not_lt] at hx
    have hle : x.1 ≤ x.2 := by
      by_contra hle
      simp only [F, reexpandScalar_eq_zero_of_not_le s t hle, mul_zero, zero_smul, norm_zero] at hx
      exact hε.not_ge hx
    exact Set.mem_biUnion (x := x.2) (not_lt.mpr (hx.trans (PadicInt.norm_smul_le_norm _ _)))
      ⟨fun i _ ↦ hle i, rfl⟩
  have hFs := (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hF).hasSum
  -- Summing first over `n` gives the re-expanded series, first over `j` the original one.
  convert hFs.prod_fiberwise fun j ↦ by
    simpa only [F, mul_smul] using (hasSum_reexpand s t hc j).const_smul (∏ i, w i ^ j i)
  exact (((Equiv.prodComm _ _).hasSum_iff.mpr hFs).prod_fiberwise fun n ↦
    (hasSum_prod_pow_mul_reexpandScalar s t w n).smul_const (c n)).tsum_eq

end Reexpansion

end MvAnalyticStage

/-! ### Pullback of polydisc stages along affine chart maps -/

section PolydiscReexpand

open MvAnalyticStage

variable {T T' ι E : Type*} [TopologicalSpace T] [DiscreteTopology T]
  [TopologicalSpace T'] [DiscreteTopology T'] [Finite T'] [Fintype ι]
  [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E]
  [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]
  (σ : T' → T) (s t : T' → ι → ℤ_[p])

omit [TopologicalSpace T'] [DiscreteTopology T'] [CompleteSpace E] in
/-- The re-expanded coefficients of a polydisc family tend to zero, uniformly over the finitely
many target charts: beyond the degrees of the finitely many large coefficients, every re-expanded
coefficient is small. -/
private theorem tendsto_reexpand_apply (c : C₀(T × (ι → ℕ), E)) :
    Tendsto (fun x : T' × (ι → ℕ) ↦ reexpand (s x.1) (t x.1) (fun n ↦ c (σ x.1, n)) x.2)
      cofinite (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hc := NormedAddGroup.tendsto_nhds_zero.mp c.tendsto_cofinite (ε / 2) (half_pos hε)
  rw [eventually_cofinite] at hc ⊢
  obtain ⟨N, hN⟩ := (hc.image fun y ↦ Finset.univ.sup y.2).bddAbove
  refine (Set.finite_univ.prod (Set.Finite.pi fun _ ↦ Set.finite_Iic N)).subset
    fun x hx ↦ ⟨trivial, fun i _ ↦ ?_⟩
  by_contra hiN
  rw [Set.mem_Iic, not_le] at hiN
  refine hx ((norm_reexpand_le _ _ (half_pos hε).le fun n hn ↦ ?_).trans_lt (half_lt_self hε))
  by_contra hcn
  have hmem : (σ x.1, n) ∈ {y | ¬‖c y‖ < ε / 2} := not_lt.mpr (not_le.mp hcn).le
  have h1 : Finset.univ.sup n ≤ N := hN ⟨_, hmem, rfl⟩
  have h2 : n i ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ i)
  exact (not_le.mpr hiN) ((hn i).trans (h2.trans h1))

/-- The **pullback of polydisc stages along affine chart maps**. Given a map `σ : T' → T` of
charts and, for each chart `b` of `T'`, the affine map `w ↦ s b + t b w` of `ℤ_pᶥ`, coordinate by
coordinate, a family of restricted power series `∑ₙ vⁿ • c(a, n)` on the charts of `T` pulls back
to the family `∑ₙ (s b + t b w)ⁿ • c(σ b, n)` on the charts of `T'`, re-expanded in the monomials
`wʲ`. It does not increase the Gauss norm. -/
noncomputable def polydiscReexpand : C₀(T × (ι → ℕ), E) →L[S] C₀(T' × (ι → ℕ), E) :=
  let L : C₀(T × (ι → ℕ), E) →ₗ[S] C₀(T' × (ι → ℕ), E) :=
    { toFun c := ZeroAtInftyContinuousMap.mkOfDiscrete _ (tendsto_reexpand_apply σ s t c)
      map_add' c d := by
        ext x
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add,
          Pi.add_apply, reexpand_def, smul_add]
        exact (hasSum_reexpand _ _ (c.tendsto_cofinite.comp
          (Prod.mk_right_injective _).tendsto_cofinite) _).summable.tsum_add
          (hasSum_reexpand _ _ (d.tendsto_cofinite.comp
            (Prod.mk_right_injective _).tendsto_cofinite) _).summable
      map_smul' r c := by
        ext x
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_smul,
          Pi.smul_apply, RingHom.id_apply, reexpand_def, smul_comm _ r]
        exact (hasSum_reexpand _ _ (c.tendsto_cofinite.comp
          (Prod.mk_right_injective _).tendsto_cofinite) _).summable.tsum_const_smul r }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun c ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg c)).mpr fun x ↦ ?_
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact norm_reexpand_le _ _ (norm_nonneg c) fun _ _ ↦ c.norm_coe_le_norm _ }

/-- The coefficients of the pullback on the chart `b` re-expand those of `c` on the chart `σ b`
along `s b + t b w`. -/
@[simp]
theorem polydiscReexpand_apply (c : C₀(T × (ι → ℕ), E)) (b : T') (j : ι → ℕ) :
    polydiscReexpand S σ s t c (b, j) = reexpand (s b) (t b) (fun n ↦ c (σ b, n)) j :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) (b, j)

/-- The pullback does not increase the Gauss norm. -/
theorem norm_polydiscReexpand_le (c : C₀(T × (ι → ℕ), E)) :
    ‖polydiscReexpand S σ s t c‖ ≤ ‖c‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg c)).mpr fun x ↦ by
    rw [polydiscReexpand_apply]
    exact norm_reexpand_le _ _ (norm_nonneg c) fun _ _ ↦ c.norm_coe_le_norm _

/-- **Realization of the pullback.** The pullback realizes, on the chart `b` at `w`, to the
realization of `c` on the chart `σ b` at the affine image `s b + t b w`. -/
theorem polydiscEval_polydiscReexpand [Finite T] (c : C₀(T × (ι → ℕ), E)) (b : T')
    (w : ι → ℤ_[p]) :
    polydiscEval p S (polydiscReexpand S σ s t c) (b, w) =
      polydiscEval p S c (σ b, fun i ↦ s b i + t b i * w i) := by
  simp only [polydiscEval_apply, polydiscReexpand_apply]
  exact (hasSum_prod_pow_smul_reexpand _ _
    (c.tendsto_cofinite.comp (Prod.mk_right_injective _).tendsto_cofinite) w).tsum_eq

end PolydiscReexpand

/-! ### Transitions between the analytic stages of `ℤ_pⁿ` -/

namespace MvAnalyticStage

variable {ι : Type*} [Fintype ι] {h : ℕ}
  {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The transition `LA_h(ℤ_pᶥ, E) → LA_{h+1}(ℤ_pᶥ, E)`. The polydisc of `a' ∈ (ZMod (p^(h+1)))ᶥ`
lies in the polydisc of its reduction `a` modulo `pʰ`, and on it the coordinates are related by
`wᵢ = bᵢ + p vᵢ`, where `bᵢ = ⌊a'ᵢ.val / pʰ⌋`. The transition re-expands `∑ₙ wⁿ • c(a, n)` in the
monomials `vʲ`. -/
noncomputable def transition : MvAnalyticStage p ι h E →L[S] MvAnalyticStage p ι (h + 1) E :=
  polydiscReexpand S (fun a' i ↦ ((a' i).val : ZMod (p ^ h)))
    (fun a' i ↦ (((a' i).val / p ^ h : ℕ) : ℤ_[p])) fun _ _ ↦ (p : ℤ_[p])

/-- The re-expansion formula for the transition: on the polydisc of `a'`, the transition
re-expands the coefficients on the polydisc of level `h` containing it along
`⌊a'.val / pʰ⌋ + p v`. -/
theorem transition_apply (c : MvAnalyticStage p ι h E) (a' : ι → ZMod (p ^ (h + 1)))
    (j : ι → ℕ) :
    transition S c (a', j) =
      reexpand (fun i ↦ (((a' i).val / p ^ h : ℕ) : ℤ_[p])) (fun _ ↦ (p : ℤ_[p]))
        (fun n ↦ c (fun i ↦ ((a' i).val : ZMod (p ^ h)), n)) j := by
  rw [transition, polydiscReexpand_apply]

/-- The underlying vector of `transition S c` does not depend on the auxiliary scalar ring `S`. -/
theorem transition_eq_transition_padicInt (c : MvAnalyticStage p ι h E) :
    transition S c = transition ℤ_[p] c := by
  ext ⟨a', j⟩
  rw [transition_apply, transition_apply]

/-- The transition does not increase norms. -/
theorem norm_transition_le (c : MvAnalyticStage p ι h E) : ‖transition S c‖ ≤ ‖c‖ :=
  norm_polydiscReexpand_le S _ _ _ c

/-- The transition is compatible with evaluation: a coefficient vector and its re-expansion on
the smaller polydiscs define the same function. -/
@[simp]
theorem eval_transition (c : MvAnalyticStage p ι h E) : eval S (transition S c) = eval S c := by
  ext z
  obtain ⟨a', v, rfl⟩ : ∃ (a' : ι → ZMod (p ^ (h + 1))) (v : ι → ℤ_[p]),
      z = fun i ↦ ((a' i).val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * v i :=
    ⟨_, _, funext fun i ↦
      (PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm (h + 1) (z i)).symm⟩
  -- The point `a' + p^(h+1) v` is `a + pʰ (b + p v)` in the polydisc of level `h` containing it.
  have hz : (fun i ↦ ((a' i).val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * v i) =
      fun i ↦ (((a' i).val : ZMod (p ^ h)).val : ℤ_[p]) +
        (p : ℤ_[p]) ^ h * ((((a' i).val / p ^ h : ℕ) : ℤ_[p]) + p * v i) := by
    funext i
    rw [PadicInt.natCast_eq_natCast_val_add_mul h (a' i).val]
    ring
  rw [eval_natCast_val_add_mul, transition, polydiscEval_polydiscReexpand, hz,
    eval_natCast_val_add_mul]

/-- Evaluation after the transition is evaluation, as an identity of continuous linear maps. -/
@[simp]
theorem eval_comp_transition :
    (eval (p := p) (ι := ι) (h := h + 1) (E := E) S).comp (transition S) = eval S :=
  ContinuousLinearMap.ext (eval_transition S)

/-- Raising the level is injective if multiplication by `p` on the coefficient module is
injective. -/
theorem transition_injective (hpE : IsSMulRegular E (p : ℤ_[p])) :
    Function.Injective (transition (p := p) (ι := ι) (h := h) (E := E) S) := fun c d hcd ↦
  eval_injective S hpE (by rw [← eval_transition S c, hcd, eval_transition])

variable {k l : ℕ}

/-- Re-expansion from level `h` to level `k`, obtained by composing adjacent transitions. -/
noncomputable def transitionLE (hhk : h ≤ k) :
    MvAnalyticStage p ι h E →L[S] MvAnalyticStage p ι k E :=
  Nat.leRecOn hhk (fun {_} L ↦ (transition S).comp L) (ContinuousLinearMap.id S _)

/-- Re-expansion from a level to itself is the identity. -/
@[simp]
theorem transitionLE_self :
    transitionLE (p := p) (ι := ι) (E := E) S (le_refl h) = ContinuousLinearMap.id S _ :=
  Nat.leRecOn_self _

/-- Re-expansion to the next target level appends one adjacent transition. -/
theorem transitionLE_succ (hhk : h ≤ k) :
    transitionLE (p := p) (ι := ι) (E := E) S (Nat.le_succ_of_le hhk) =
      (transition S).comp (transitionLE S hhk) :=
  Nat.leRecOn_succ hhk _

/-- Re-expansion to the adjacent level is the transition. -/
@[simp]
theorem transitionLE_succ_self :
    transitionLE (p := p) (ι := ι) (E := E) S (Nat.le_succ h) = transition S := by
  rw [transitionLE_succ S (le_refl h), transitionLE_self, ContinuousLinearMap.comp_id]

/-- Re-expansion through an intermediate level equals re-expansion to the final level. -/
@[simp]
theorem transitionLE_comp (hhk : h ≤ k) (hkl : k ≤ l) :
    (transitionLE (p := p) (ι := ι) (E := E) S hkl).comp (transitionLE S hhk) =
      transitionLE S (hhk.trans hkl) := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    rw [transitionLE_succ S hkl, transitionLE_succ S (hhk.trans hkl),
      ContinuousLinearMap.comp_assoc, ih]

/-- Applying two successive re-expansions is the re-expansion across the combined levels. -/
@[simp]
theorem transitionLE_transitionLE (hhk : h ≤ k) (hkl : k ≤ l) (c : MvAnalyticStage p ι h E) :
    transitionLE S hkl (transitionLE S hhk c) = transitionLE S (hhk.trans hkl) c := by
  simpa only [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (transitionLE_comp S hhk hkl) c

/-- The analytic stages of `ℤ_pᶥ` form a directed system under re-expansion. -/
instance instDirectedSystemTransitionLE :
    DirectedSystem (fun h ↦ MvAnalyticStage p ι h E)
      (fun {_ _} hhk ↦ transitionLE (p := p) (ι := ι) (E := E) S hhk) where
  map_self := fun {_} c ↦ by simp
  map_map := fun {_ _ _} hhk hkl c ↦ transitionLE_transitionLE S hhk hkl c

/-- Re-expansion between any two levels does not increase the Gauss norm. -/
theorem norm_transitionLE_le (hhk : h ≤ k) (c : MvAnalyticStage p ι h E) :
    ‖transitionLE S hhk c‖ ≤ ‖c‖ := by
  induction k, hhk using Nat.le_induction with
  | base => simp
  | succ k hhk ih =>
    rw [transitionLE_succ S hhk, ContinuousLinearMap.comp_apply]
    exact (norm_transition_le S _).trans ih

/-- Re-expansion between any two levels preserves the evaluated function. -/
@[simp]
theorem eval_transitionLE (hhk : h ≤ k) (c : MvAnalyticStage p ι h E) :
    eval S (transitionLE S hhk c) = eval S c := by
  induction k, hhk using Nat.le_induction with
  | base => simp
  | succ k hhk ih =>
    rw [transitionLE_succ S hhk, ContinuousLinearMap.comp_apply, eval_transition, ih]

/-- Evaluation after re-expansion between two levels is evaluation, as an identity of continuous
linear maps. -/
@[simp]
theorem eval_comp_transitionLE (hhk : h ≤ k) :
    (eval (p := p) (ι := ι) (h := k) (E := E) S).comp (transitionLE S hhk) = eval S :=
  ContinuousLinearMap.ext (eval_transitionLE S hhk)

/-- Re-expansion between any two levels is injective if multiplication by `p` on the coefficient
module is injective. -/
theorem transitionLE_injective (hpE : IsSMulRegular E (p : ℤ_[p])) (hhk : h ≤ k) :
    Function.Injective (transitionLE (p := p) (ι := ι) (E := E) S hhk) := fun c d hcd ↦
  eval_injective S hpE (by rw [← eval_transitionLE S hhk c, hcd, eval_transitionLE])

end MvAnalyticStage

end TauCeti
