/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.AnalyticStage

/-!
# Analytic functions on finitely many polydiscs

Let `T` be a finite set of charts and `ι` a finite set of coordinates. A function analytic on the
closed unit polydiscs `ℤ_pᶥ` of the charts `t ∈ T` is a family of restricted power series

`w ↦ ∑ₙ wⁿ • c(t, n)`,  `wⁿ = ∏ᵢ wᵢ ^ nᵢ`,

in the normalized chart coordinates `w ∈ ℤ_pᶥ`, whose coefficients `c(t, n)` tend to zero. With
coefficients in a complete ultrametric normed `ℤ_p`-module `E`, the coefficient families make up
the Banach space `C₀(T × (ι → ℕ), E)` of families tending to zero, normed by the largest
coefficient. This space is used directly as the analytic stage on the polydiscs: in the
applications the chart of `t` is `z = a_t + pʰ w` for a centre `a_t` and a radius `p⁻ʰ`, and the
stage is the radius-`h` stage of the compact `p`-adic manifold covered by these charts. Taking
`E` to be a Banach algebra `A` gives the stages of `A`-valued analytic functions.

The realization `TauCeti.polydiscEval p S` sends a coefficient family to the continuous function
`(t, w) ↦ ∑ₙ wⁿ • c(t, n)` on `T × ℤ_pᶥ`. It is linear over every scalar ring acting on `E`
compatibly with `ℤ_p`, and does not increase norms. Its values are the sums of the power series
(`TauCeti.hasSum_polydiscEval_apply`); a monomial supported on one chart realizes to that
monomial on that chart and to zero on the others (`TauCeti.polydiscEval_single`); and for zero
coordinates the realization reads off the constant coefficient of each chart
(`TauCeti.polydiscEval_apply_of_isEmpty`).

The coefficient families are kept distinct from the functions they define, and the main result
is that no information is lost when multiplication by `p` on `E` is injective, for instance over
a field of characteristic zero: the realization is injective
(`TauCeti.polydiscEval_injective`). This rests on the identity theorem for restricted power
series in several variables (`TauCeti.eq_zero_of_forall_tsum_prod_pow_smul_eq_zero`): a family
tending to zero whose power series vanishes at every point of `ℤ_pᶥ` is zero. It is proved by
induction on the coordinates. Splitting off one coordinate `w₀` writes the series as
`∑ₖ w₀ᵏ • eₖ(w')`, where the inner sums `eₖ(w')` again tend to zero; the one-variable identity
theorem, the injectivity of `TauCeti.AnalyticStage.eval` on the single disc `ℤ_p`, kills every
`eₖ(w')`, and the induction hypothesis kills their coefficients. Without the regularity
hypothesis the realization need not be injective: if `p • e = 0` with `e ≠ 0`, the monomials
`wᵖ • e` and `w • e` have the same realization on `ℤ_p`, since `wᵖ - w ∈ pℤ_p`.

For coefficients in a Banach space over `ℚ_p` carrying a jointly injective family of functionals
into fields, coefficient recovery on `ℤ_pⁿ` is also
`TauCeti.MvPowerSeries.IsRestrictedFamily.eq_zero_of_familyEval_padicInt_eq_zero`, proved by
Strassmann's theorem. The identity theorem here needs neither a `ℚ_p`-structure nor functionals,
only that `p` is a nonzerodivisor on `E`, so it also applies to integral coefficient lattices such
as `ℤ_p` or the unit ball of a Banach algebra.

## Main definitions

* `TauCeti.polydiscEval p S`: the realization
  `C₀(T × (ι → ℕ), E) →L[S] C(T × (ι → ℤ_p), E)`.

## Main results

* `TauCeti.hasSum_polydiscEval_apply`, `TauCeti.polydiscEval_apply`: the realization at
  `(t, w)` is the sum `∑ₙ wⁿ • c(t, n)`.
* `TauCeti.norm_polydiscEval_le`, `TauCeti.opNorm_polydiscEval_le_one`: the realization does
  not increase norms.
* `TauCeti.polydiscEval_single`: the realization of a monomial on one chart.
* `TauCeti.polydiscEval_apply_of_isEmpty`: zero-dimensional charts.
* `TauCeti.eq_zero_of_forall_tsum_prod_pow_smul_eq_zero`: the identity theorem for restricted
  power series on `ℤ_pᶥ`.
* `TauCeti.polydiscEval_injective`: the realization is injective when multiplication by `p` on
  `E` is injective.

## References

* P. Schneider, J. Teitelbaum, *Locally analytic distributions and p-adic representation theory,
  with applications to GL₂*, J. Amer. Math. Soc. 15 (2002), 443–468, §1.
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §5.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

/-! ### The one-variable identity theorem -/

section OneVariable

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The one-variable identity theorem, read off from the injectivity of the evaluation of the
analytic stage of level `0`, whose single disc is `ℤ_p` with coordinate `w`. -/
private theorem eq_zero_of_forall_tsum_pow_smul_eq_zero (hpE : IsSMulRegular E (p : ℤ_[p]))
    {f : ℕ → E} (hf : Tendsto f cofinite (𝓝 0)) (h : ∀ w : ℤ_[p], ∑' n, w ^ n • f n = 0) :
    f = 0 := by
  have hfin (n : ℕ) : Finite (Prod.snd ⁻¹' {n} : Set (ZMod (p ^ 0) × ℕ)) :=
    (Set.finite_univ.prod (Set.finite_singleton n)).subset (fun x hx ↦ ⟨trivial, hx⟩)
  let c : AnalyticStage p 0 E := ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ f i.2)
    (hf.comp (Tendsto.cofinite_of_finite_preimage_singleton hfin))
  have hc' (i : ZMod (p ^ 0) × ℕ) : c i = f i.2 := by
    simp only [c, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  have hc : AnalyticStage.eval ℤ_[p] c = 0 := by
    ext w
    have hw := AnalyticStage.eval_natCast_val_add_mul ℤ_[p] c 0 w
    simp only [ZMod.val_zero, Nat.cast_zero, pow_zero, one_mul, zero_add, hc'] at hw
    rw [hw, ContinuousMap.zero_apply]
    exact h w
  have h0 := AnalyticStage.eval_injective ℤ_[p] hpE (hc.trans (map_zero _).symm)
  funext n
  have h1 := congr($h0 (0, n))
  rwa [hc', _root_.zero_apply] at h1

end OneVariable

/-! ### The identity theorem in several variables -/

section IdentityTheorem

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- If a family on a product tends to zero, then so do the sums of its fibres weighted by
monomials. -/
private theorem tendsto_tsum_prod_pow_smul {ι : Type*} [Fintype ι] {g : ℕ × (ι → ℕ) → E}
    (hg : Tendsto g cofinite (𝓝 0)) (w : ι → ℤ_[p]) :
    Tendsto (fun k ↦ ∑' m, (∏ i, w i ^ m i) • g (k, m)) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero] at hg ⊢
  intro ε hε
  have hB := hg (ε / 2) (half_pos hε)
  rw [eventually_cofinite] at hB ⊢
  refine (hB.image Prod.fst).subset fun k hk ↦ ?_
  by_contra hkB
  refine hk (lt_of_le_of_lt ?_ (half_lt_self hε))
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le fun m ↦ ?_
  refine (norm_smul_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
  by_contra hm
  exact hkB ⟨(k, m), fun hlt ↦ hm hlt.le, rfl⟩

/-- The induction step of the identity theorem: adding one coordinate. -/
private theorem eq_zero_of_forall_tsum_prod_pow_smul_eq_zero_option
    (hpE : IsSMulRegular E (p : ℤ_[p])) {ι : Type*} [Fintype ι]
    (ih : ∀ f : (ι → ℕ) → E, Tendsto f cofinite (𝓝 0) →
      (∀ w : ι → ℤ_[p], ∑' n, (∏ i, w i ^ n i) • f n = 0) → f = 0)
    {f : (Option ι → ℕ) → E} (hf : Tendsto f cofinite (𝓝 0))
    (h : ∀ w : Option ι → ℤ_[p], ∑' n, (∏ i, w i ^ n i) • f n = 0) : f = 0 := by
  -- Split off the coordinate `none`: `g (k, m)` is the coefficient of `w₀ᵏ w'ᵐ`.
  let e : (Option ι → ℕ) ≃ ℕ × (ι → ℕ) := Equiv.piOptionEquivProd
  let g : ℕ × (ι → ℕ) → E := f ∘ e.symm
  have hg : Tendsto g cofinite (𝓝 0) := hf.comp e.symm.injective.tendsto_cofinite
  -- The inner sums in the remaining coordinates vanish identically.
  have hinner (w' : ι → ℤ_[p]) (k : ℕ) : ∑' m, (∏ i, w' i ^ m i) • g (k, m) = 0 := by
    refine congrFun (eq_zero_of_forall_tsum_pow_smul_eq_zero hpE
      (tendsto_tsum_prod_pow_smul hg w') fun w₀ ↦ ?_) k
    have hsum : HasSum (fun km : ℕ × (ι → ℕ) ↦ (w₀ ^ km.1 * ∏ i, w' i ^ km.2 i) • g km) 0 := by
      have hw := h (Equiv.piOptionEquivProd.symm (w₀, w'))
      rw [← e.symm.tsum_eq] at hw
      simp only [Fintype.prod_option] at hw
      rw [← hw]
      refine (summable_smul_of_tendsto_of_norm_le_one hg fun _ ↦
        PadicInt.norm_le_one _).hasSum.congr_fun fun km ↦ ?_
      simp [g, e]
    refine (hsum.prod_fiberwise fun k ↦ ?_).tsum_eq
    simpa only [mul_smul] using
      ((summable_smul_of_tendsto_of_norm_le_one (f := fun m ↦ g (k, m))
        (c := fun m ↦ ∏ i, w' i ^ m i) (hg.comp (Prod.mk_right_injective k).tendsto_cofinite)
        fun _ ↦ PadicInt.norm_le_one _).hasSum).const_smul (w₀ ^ k)
  -- By the induction hypothesis every coefficient vanishes.
  have hgk (k : ℕ) : (fun m ↦ g (k, m)) = 0 :=
    ih _ (hg.comp (Prod.mk_right_injective k).tendsto_cofinite) fun w' ↦ hinner w' k
  funext n
  have hn := congrFun (hgk (n none)) fun i ↦ n (some i)
  rw [← e.symm_apply_apply n]
  exact hn

/-- **Identity theorem for restricted power series on `ℤ_pᶥ`.** If multiplication by `p` on `E`
is injective, a family of coefficients `f : (ι → ℕ) → E` tending to zero whose power series
`∑ₙ wⁿ • f n` vanishes at every point `w` of `ℤ_pᶥ` is zero. -/
theorem eq_zero_of_forall_tsum_prod_pow_smul_eq_zero (hpE : IsSMulRegular E (p : ℤ_[p]))
    {ι : Type*} [Fintype ι] {f : (ι → ℕ) → E} (hf : Tendsto f cofinite (𝓝 0))
    (h : ∀ w : ι → ℤ_[p], ∑' n, (∏ i, w i ^ n i) • f n = 0) : f = 0 := by
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ f : (ι → ℕ) → E,
    Tendsto f cofinite (𝓝 0) → (∀ w : ι → ℤ_[p], ∑' n, (∏ i, w i ^ n i) • f n = 0) → f = 0)
    ?_ ?_ (fun α _ ih _ hf h ↦ eq_zero_of_forall_tsum_prod_pow_smul_eq_zero_option hpE ih hf h)
    ι f hf h
  · -- Transport along an equivalence of coordinate sets.
    intro α β _ σ ih f hf h
    let _ : Fintype α := Fintype.ofEquiv β σ.symm
    let r : (α → ℕ) ≃ (β → ℕ) := σ.arrowCongr (Equiv.refl ℕ)
    have h0 := ih (f ∘ r) (hf.comp r.injective.tendsto_cofinite) fun w ↦ by
      rw [← h (w ∘ σ.symm), ← r.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      congr 1
      exact Fintype.prod_equiv σ _ _ fun i ↦ by simp [r]
    funext m
    have h1 := congrFun h0 (r.symm m)
    rwa [Function.comp_apply, r.apply_symm_apply] at h1
  · -- No coordinates: the series is its constant coefficient.
    intro f _ h
    funext n
    have h1 := h isEmptyElim
    rw [tsum_eq_single n fun m hm ↦ absurd (Subsingleton.elim m n) hm] at h1
    simpa using h1

end IdentityTheorem

/-! ### The realization of the polydisc stage -/

section Realization

variable {T ι E : Type*} [TopologicalSpace T] [DiscreteTopology T] [Finite T] [Fintype ι]
  [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]

open scoped Classical in
/-- The monomial `wⁿ • e` on the chart of `t`, extended by zero, as a function of `(s, w)`. -/
private noncomputable def polydiscTerm (i : T × (ι → ℕ)) (e : E) : C(T × (ι → ℤ_[p]), E) where
  toFun y := if y.1 = i.1 then (∏ j, y.2 j ^ i.2 j) • e else 0
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun b ↦ by
    by_cases hb : b = i.1
    · simp only [hb, ite_true]
      fun_prop
    · simp only [hb, ite_false]
      fun_prop

private theorem norm_polydiscTerm_le (i : T × (ι → ℕ)) (e : E) :
    ‖polydiscTerm (p := p) i e‖ ≤ ‖e‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg e)).mpr fun y ↦ by
    simp only [polydiscTerm, ContinuousMap.coe_mk]
    split_ifs
    · exact (norm_smul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg e) (PadicInt.norm_le_one _))
    · simp

variable [IsUltrametricDist E] [CompleteSpace E]

/-- The family of power series with coefficient family `c`, as a continuous function of the
chart and the chart coordinates. -/
private noncomputable def polydiscSeries (c : C₀(T × (ι → ℕ), E)) : C(T × (ι → ℤ_[p]), E) :=
  ∑' i, polydiscTerm i (c i)

private theorem summable_polydiscTerm (c : C₀(T × (ι → ℕ), E)) :
    Summable fun i ↦ polydiscTerm (p := p) i (c i) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (fun i ↦ norm_polydiscTerm_le i (c i))
      (tendsto_zero_iff_norm_tendsto_zero.mp c.tendsto_cofinite)

private theorem hasSum_polydiscSeries_apply (c : C₀(T × (ι → ℕ), E))
    (y : T × (ι → ℤ_[p])) :
    HasSum (fun n ↦ (∏ j, y.2 j ^ n j) • c (y.1, n)) (polydiscSeries c y) := by
  classical
  have hsum : HasSum (fun i ↦ polydiscTerm i (c i) y) (polydiscSeries c y) := by
    simpa [polydiscSeries] using
      (summable_polydiscTerm c).hasSum.mapL (ContinuousMap.evalCLM ℤ_[p] y)
  have hinj : Function.Injective fun n : ι → ℕ ↦ (y.1, n) := Prod.mk_right_injective y.1
  refine ((hinj.hasSum_iff fun i hi ↦ ?_).mpr hsum).congr_fun ?_
  · have hne : y.1 ≠ i.1 := fun he ↦ hi ⟨i.2, by simp [he]⟩
    simp [polydiscTerm, hne]
  · intro n
    simp [polydiscTerm]

omit [CompleteSpace E] in
private theorem norm_polydiscSeries_le (c : C₀(T × (ι → ℕ), E)) :
    ‖polydiscSeries (p := p) c‖ ≤ ‖c‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg c) fun i ↦
    (norm_polydiscTerm_le i (c i)).trans (c.norm_coe_le_norm i)

variable (p) (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]
  [SMulCommClass ℤ_[p] S E]

/-- The **realization** of the analytic stage on finitely many polydiscs: the coefficient family
`c` defines the continuous function `(t, w) ↦ ∑ₙ wⁿ • c(t, n)` on `T × ℤ_pᶥ`, where
`wⁿ = ∏ᵢ wᵢ ^ nᵢ` and `w` is the normalized coordinate on the chart of `t`. It is linear over
every scalar ring `S` acting on `E` compatibly with `ℤ_p`. -/
noncomputable def polydiscEval : C₀(T × (ι → ℕ), E) →L[S] C(T × (ι → ℤ_[p]), E) :=
  let L : C₀(T × (ι → ℕ), E) →ₗ[S] C(T × (ι → ℤ_[p]), E) :=
    { toFun c := polydiscSeries c
      map_add' c d := by
        ext y
        simp only [ContinuousMap.add_apply, FunLike.coe_add, Pi.add_apply,
          smul_add, (hasSum_polydiscSeries_apply _ _).tsum_eq.symm]
        exact (hasSum_polydiscSeries_apply c y).summable.tsum_add
          (hasSum_polydiscSeries_apply d y).summable
      map_smul' s c := by
        ext y
        simp only [ContinuousMap.smul_apply, RingHom.id_apply,
          FunLike.coe_smul, Pi.smul_apply,
          (hasSum_polydiscSeries_apply _ _).tsum_eq.symm, smul_comm _ s]
        exact (hasSum_polydiscSeries_apply c y).summable.tsum_const_smul s }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun c ↦ by
      rw [one_mul]
      exact norm_polydiscSeries_le c }

variable {p}

/-- The realization of `c` at `(t, w)` is the sum of the power series `∑ₙ wⁿ • c(t, n)` of the
chart `t` at the point `w`. -/
theorem hasSum_polydiscEval_apply (c : C₀(T × (ι → ℕ), E)) (t : T) (w : ι → ℤ_[p]) :
    HasSum (fun n ↦ (∏ i, w i ^ n i) • c (t, n)) (polydiscEval p S c (t, w)) :=
  hasSum_polydiscSeries_apply c (t, w)

/-- The realization of `c` at `(t, w)` is `∑' n, wⁿ • c(t, n)`. -/
theorem polydiscEval_apply (c : C₀(T × (ι → ℕ), E)) (t : T) (w : ι → ℤ_[p]) :
    polydiscEval p S c (t, w) = ∑' n, (∏ i, w i ^ n i) • c (t, n) :=
  (hasSum_polydiscEval_apply S c t w).tsum_eq.symm

/-- The realization does not increase norms: the supremum of a family of restricted power series
on the polydiscs is at most its largest coefficient. -/
theorem norm_polydiscEval_le (c : C₀(T × (ι → ℕ), E)) : ‖polydiscEval p S c‖ ≤ ‖c‖ :=
  norm_polydiscSeries_le c

/-- The realization has operator norm at most `1`. -/
theorem opNorm_polydiscEval_le_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℤ_[p] 𝕜 E] :
    ‖polydiscEval (T := T) (ι := ι) (E := E) p 𝕜‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    simpa using norm_polydiscEval_le 𝕜 c

/-- The realization of the monomial `single (t, n) e` is `wⁿ • e` on the chart of `t` and zero on
the other charts. -/
theorem polydiscEval_single [DecidableEq T] (t : T) (n : ι → ℕ) (e : E) (s : T)
    (w : ι → ℤ_[p]) :
    polydiscEval p S (ZeroAtInftyContinuousMap.single (t, n) e) (s, w) =
      if s = t then (∏ i, w i ^ n i) • e else 0 := by
  rw [polydiscEval_apply, tsum_eq_single n]
  · by_cases hs : s = t <;> simp [ZeroAtInftyContinuousMap.single_apply, hs]
  · intro m hm
    simp [ZeroAtInftyContinuousMap.single_apply, hm]

/-- On zero-dimensional charts the realization reads off the constant coefficient of each chart:
the realized functions are the locally constant functions on `T`. -/
theorem polydiscEval_apply_of_isEmpty [IsEmpty ι] (c : C₀(T × (ι → ℕ), E)) (t : T)
    (w : ι → ℤ_[p]) : polydiscEval p S c (t, w) = c (t, default) := by
  rw [polydiscEval_apply, tsum_eq_single default fun m hm ↦ absurd (Subsingleton.elim m _) hm]
  simp

/-- **Injectivity of the realization.** If multiplication by `p` on `E` is injective, a family of
restricted power series on the polydiscs is determined by the function it defines on
`T × ℤ_pᶥ`. -/
theorem polydiscEval_injective (hpE : IsSMulRegular E (p : ℤ_[p])) :
    Function.Injective (polydiscEval (T := T) (ι := ι) (E := E) p S) := by
  refine (injective_iff_map_eq_zero (polydiscEval p S)).mpr fun c hc ↦ ?_
  ext ⟨t, n⟩
  have hct := eq_zero_of_forall_tsum_prod_pow_smul_eq_zero hpE
    (c.tendsto_cofinite.comp (Prod.mk_right_injective t).tendsto_cofinite) fun w ↦ by
      simpa [hc] using (polydiscEval_apply S c t w).symm
  exact congrFun hct n

end Realization

end TauCeti
