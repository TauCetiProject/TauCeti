/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.NumberTheory.Padics.MahlerBasis.Pi

import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Binomial-analytic functions on `ℤ_pᶥ`

For a finite set of variables `ι`, every continuous function `f : ℤ_pᶥ → Λ` with values in a
complete ultrametric normed ring is the sum of its multivariable Mahler series
`f(x) = ∑_α (∏ᵢ (xᵢ choose αᵢ)) • a_α(f)` (`TauCeti.PadicInt.hasSum_mvMahler`). Fix radii
`ρ : ι → ℝ` with `1 ≤ ρ i`, and weight the multi-index `α` by `ρ ^ α = ∏ᵢ ρᵢ ^ αᵢ`. The function `f`
is *binomial-analytic of radius `ρ`* when its Mahler coefficients decay faster than these weights,
`‖a_α(f)‖ ρ ^ α → 0`; it is moreover *integral* when `‖a_α(f)‖ ρ ^ α ≤ 1` for every `α`.

These are the function algebras `C_{r,ϖ}(G, Λ)` and `C_{r,ϖ}(G, Λ°)` of Anschütz, Le Bras,
Rodríguez Camargo and Scholze, read in the coordinates `ℤ_p^d ≃ G` of a uniform pro-`p` group `G`
with ordered basis `g₁, …, g_d` and `p`-valuation `w`: the condition there is
`|a_α|_ϖ r ^ τ(α) → 0` with `τ(α) = ∑ᵢ w(gᵢ) αᵢ`, which is the condition here for the radii
`ρᵢ = r ^ w(gᵢ)`. For equal radii `ρᵢ = r > 1` and a `ℚ_p`-Banach algebra `Λ`, Lazard's criterion
says that the union over `r` of these algebras is the algebra of locally analytic functions on
`ℤ_pᶥ`; this is
`TauCeti.MvLocallyAnalytic.mem_range_eval_iff_exists_mem_binomialAnalyticSubalgebra`, in
`TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.Mahler`.

The point of this file is that the binomial-analytic functions form a ring. The Mahler
coefficients of a pointwise product are a finite integral combination of products of Mahler
coefficients of the factors (`TauCeti.PadicInt.mvMahlerCoeff_mul_mem_closure`): the coefficient
of `f g` at `γ` only involves the products `a_α(f) a_β(g)` with `α, β ≤ γ ≤ α + β`. For such
indices `ρ ^ γ ≤ ρ ^ α ρ ^ β`, since every `ρᵢ ≥ 1`, so the weighted coefficient bounds are
submultiplicative (`Finset.prod_pow_le_prod_pow_mul_prod_pow`,
`TauCeti.PadicInt.norm_mvMahlerCoeff_mul_mul_prod_pow_le`) and the decay
condition passes to products (`TauCeti.PadicInt.tendsto_norm_mvMahlerCoeff_mul_mul_prod_pow`).

## Main definitions

* `TauCeti.PadicInt.binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ`: the `𝕜`-subalgebra of `C(ℤ_pᶥ, Λ)` of
  the functions whose Mahler coefficients satisfy `‖a_α(f)‖ ρ ^ α → 0`, for any `𝕜`-algebra `Λ`.
* `TauCeti.PadicInt.integralBinomialAnalyticSubring p R ρ hρ`: the subring of `C(ℤ_pᶥ, R)` of the
  functions that moreover satisfy `‖a_α(f)‖ ρ ^ α ≤ 1` for every `α`.

## Main results

* `TauCeti.PadicInt.mvMahlerCoeff_mul_mem_closure`: the Mahler coefficient of a product at `γ` is
  an integral combination of the products `a_α(f) a_β(g)` with `α, β ≤ γ ≤ α + β`.
* `TauCeti.PadicInt.mvMahlerCoeff_mvMahler_mul_mvMahler_eq_zero_of_not_le`: in particular the
  product of the binomial functions of `α` and `β` only has Mahler coefficients at `γ ≤ α + β`.
* `TauCeti.PadicInt.norm_mvMahlerCoeff_mul_le`: the ultrametric bound on these combinations.
* `TauCeti.PadicInt.norm_mvMahlerCoeff_mul_mul_prod_pow_le`,
  `TauCeti.PadicInt.tendsto_norm_mvMahlerCoeff_mul_mul_prod_pow`: the weighted coefficient bounds
  and the decay condition pass to products.
* `TauCeti.PadicInt.norm_le_one_of_mem_integralBinomialAnalyticSubring`: integral
  binomial-analytic functions take values in the unit ball.
* `TauCeti.PadicInt.mvMahlerTerm_mem_binomialAnalyticSubalgebra`,
  `TauCeti.PadicInt.mvMahlerTerm_mem_integralBinomialAnalyticSubring_iff`: the Mahler terms
  `x ↦ (∏ᵢ (xᵢ choose αᵢ)) • a` are binomial-analytic of every radius, and integral exactly when
  `‖a‖ ρ ^ α ≤ 1`.
* `TauCeti.PadicInt.binomialAnalyticSubalgebra_anti`,
  `TauCeti.PadicInt.integralBinomialAnalyticSubring_anti`: the conditions become stronger as the
  radii grow.

## References

* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Chapitre III, §1.3.
* J. Anschütz, A.-C. Le Bras, J. E. Rodríguez Camargo, P. Scholze, *Analytic prismatization*,
  §5.2, Definition 5.2.15 and Lemma 5.2.16.
-/

public section

open Finset Filter Function Topology
open scoped fwdDiff

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.PadicInt

/-! ### Mahler coefficients of products -/

section Product

/-- For a multi-index `α'` vanishing at `i`, the Mahler coefficient at `α'` of the `a`-th forward
difference of `f` along the coordinate `i` is the Mahler coefficient of `f` at the multi-index
obtained from `α'` by setting its `i`-th entry to `a`. -/
private theorem mvMahlerCoeff_fwdDiff_iter_of_eq_zero {E : Type*} [AddCommGroup E]
    (f : (ι → ℤ_[p]) → E) {α' : ι → ℕ} {i : ι} (hi : α' i = 0) (a : ℕ) :
    mvMahlerCoeff (Δ_[Pi.single i 1]^[a] f) α' = mvMahlerCoeff f (update α' i a) := by
  rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter f (update α' i a) i, update_self, update_idem,
    update_eq_self_iff.2 hi.symm]

variable {R : Type*} [Ring R]

/-- The **Mahler coefficients of a product** in several variables: the coefficient of `f * g` at
`γ` is an integral combination of the products `a_α(f) a_β(g)` of Mahler coefficients of the
factors with `α ≤ γ`, `β ≤ γ` and `γ ≤ α + β`. -/
theorem mvMahlerCoeff_mul_mem_closure (f g : (ι → ℤ_[p]) → R) (γ : ι → ℕ) :
    mvMahlerCoeff (f * g) γ ∈ AddSubgroup.closure {x | ∃ α β, α ≤ γ ∧ β ≤ γ ∧ γ ≤ α + β ∧
      mvMahlerCoeff f α * mvMahlerCoeff g β = x} := by
  -- Strong induction on `|γ|`, peeling off one coordinate `i` with `γ i ≠ 0` by the discrete
  -- Leibniz rule for the iterated forward difference along `i`.
  induction hn : ∑ i, γ i using Nat.strong_induction_on generalizing f g γ with
  | _ n ih =>
  by_cases hγ : γ = 0
  · subst hγ
    exact AddSubgroup.subset_closure ⟨0, 0, le_rfl, le_rfl, le_rfl, by simp⟩
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by simpa [funext_iff] using hγ
  set γ' := update γ i 0
  have hγ'i : γ' i = 0 := by simp [γ']
  have hlt : ∑ j, γ' j < n := by
    rw [← hn, ← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ _ (mem_univ i),
      hγ'i, Finset.sum_congr rfl fun j hj ↦ update_of_ne (ne_of_mem_erase hj) _ _]
    omega
  -- The Mahler coefficient at `γ'` as an additive map, to pass it through the Leibniz sum.
  let L : ((ι → ℤ_[p]) → R) →+ R := AddMonoidHom.mk' (mvMahlerCoeff · γ') fun F G ↦
    mvMahlerCoeff_add F G γ'
  have hL : Δ_[Pi.single i 1]^[γ i] (f * g) = ∑ a ∈ range (γ i + 1), ∑ b ∈ range (a + 1),
      ((γ i).choose a * a.choose b) • (Δ_[Pi.single i 1]^[a] f *
        Δ_[Pi.single i 1]^[γ i - a + b] g) := by
    ext x
    simpa [Finset.sum_apply] using
      fwdDiff_iter_smul_eq_sum_range_sum_range (Pi.single i 1) f g (γ i) x
  have hrw : mvMahlerCoeff (f * g) γ = L (Δ_[Pi.single i 1]^[γ i] (f * g)) := by
    simp only [L, AddMonoidHom.mk'_apply]
    rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter _ γ i]
  rw [hrw, hL]
  simp only [map_sum, map_nsmul]
  refine AddSubgroup.sum_mem _ fun a ha ↦ AddSubgroup.sum_mem _ fun b hb ↦
    AddSubgroup.nsmul_mem _ ?_ _
  have ha : a ≤ γ i := Nat.lt_succ_iff.1 (mem_range.1 ha)
  have hb : b ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hb)
  refine AddSubgroup.closure_mono ?_ (ih _ hlt _ _ γ' rfl)
  -- A product of coefficients of the differenced factors is a product of coefficients of `f`
  -- and `g`, with the indices raised at `i`.
  rintro _ ⟨α', β', hα', hβ', hγαβ, rfl⟩
  have hα'i : α' i = 0 := Nat.le_zero.1 (hγ'i ▸ hα' i)
  have hβ'i : β' i = 0 := Nat.le_zero.1 (hγ'i ▸ hβ' i)
  refine ⟨update α' i a, update β' i (γ i - a + b), update_le_iff.2 ⟨ha, (le_update_iff.1 hα').2⟩,
    update_le_iff.2 ⟨by omega, (le_update_iff.1 hβ').2⟩, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simp only [Pi.add_apply, update_self]
      omega
    · simpa [hj, γ'] using hγαβ j
  · rw [mvMahlerCoeff_fwdDiff_iter_of_eq_zero f hα'i, mvMahlerCoeff_fwdDiff_iter_of_eq_zero g hβ'i]

/-- The product of the binomial functions of `α` and `β` has Mahler coefficients only at the
multi-indices `γ ≤ α + β`. -/
theorem mvMahlerCoeff_mvMahler_mul_mvMahler_eq_zero_of_not_le {α β γ : ι → ℕ} (h : ¬γ ≤ α + β) :
    mvMahlerCoeff (⇑(mvMahler (p := p) α) * ⇑(mvMahler β)) γ = 0 := by
  have hterm (δ : ι → ℕ) : ⇑(mvMahlerTerm (p := p) (1 : ℤ_[p]) δ) = ⇑(mvMahler δ) := by
    ext x
    simp [mvMahlerTerm_apply]
  have hcoeff (δ δ' : ι → ℕ) : mvMahlerCoeff (⇑(mvMahler (p := p) δ)) δ' =
      if δ' = δ then 1 else 0 := by
    rw [← hterm, mvMahlerCoeff_mvMahlerTerm]
  -- Every product of coefficients in the closure vanishes, since `α' = α` and `β' = β` would
  -- force `γ ≤ α + β`.
  have hle : {x | ∃ α' β', α' ≤ γ ∧ β' ≤ γ ∧ γ ≤ α' + β' ∧
      mvMahlerCoeff (⇑(mvMahler (p := p) α)) α' * mvMahlerCoeff (⇑(mvMahler β)) β' = x} ⊆
        ((⊥ : AddSubgroup ℤ_[p]) : Set ℤ_[p]) := by
    rintro _ ⟨α', β', -, -, hγ, rfl⟩
    rw [hcoeff, hcoeff]
    split_ifs with h₁ h₂ <;> simp_all
  simpa using (AddSubgroup.closure_le _).2 hle (mvMahlerCoeff_mul_mem_closure _ _ γ)

end Product

/-! ### Weights and weighted coefficients -/

section Weight

variable {E : Type*} [SeminormedAddCommGroup E] {ρ σ : ι → ℝ}

omit [DecidableEq ι] in
/-- The weight `ρ ^ α` is nonnegative for radii `ρᵢ ≥ 1`. -/
private theorem prod_radius_pow_nonneg (hρ : ∀ i, 1 ≤ ρ i) (α : ι → ℕ) : 0 ≤ ∏ i, ρ i ^ α i :=
  prod_pow_nonneg (fun i _ ↦ zero_le_one.trans (hρ i)) α

/-- The weighted Mahler coefficients `‖a_α(f)‖ ρ ^ α` are nonnegative for radii `ρᵢ ≥ 1`. -/
private theorem norm_mvMahlerCoeff_mul_prod_pow_nonneg (hρ : ∀ i, 1 ≤ ρ i)
    (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) : 0 ≤ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i :=
  mul_nonneg (norm_nonneg _) (prod_radius_pow_nonneg hρ α)

/-- The weighted Mahler coefficients `‖a_α(f)‖ ρ ^ α` grow with the radii `ρᵢ ≥ 1`. -/
private theorem norm_mvMahlerCoeff_mul_prod_pow_le_of_le (hρ : ∀ i, 1 ≤ ρ i) (h : ρ ≤ σ)
    (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i ≤ ‖mvMahlerCoeff f α‖ * ∏ i, σ i ^ α i :=
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ ↦ pow_nonneg (zero_le_one.trans (hρ i)) _)
    fun i _ ↦ pow_le_pow_left₀ (zero_le_one.trans (hρ i)) (h i) _) (norm_nonneg _)

end Weight

section Norm

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R]

/-- The ultrametric bound on the Mahler coefficients of a product: the coefficient of `f * g` at
`γ` is bounded by any bound on the products `a_α(f) a_β(g)` with `α, β ≤ γ ≤ α + β`. -/
theorem norm_mvMahlerCoeff_mul_le {f g : (ι → ℤ_[p]) → R} {γ : ι → ℕ} {c : ℝ}
    (h : ∀ α β, α ≤ γ → β ≤ γ → γ ≤ α + β → ‖mvMahlerCoeff f α * mvMahlerCoeff g β‖ ≤ c) :
    ‖mvMahlerCoeff (f * g) γ‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h γ γ le_rfl le_rfl le_add_self)
  refine AddSubgroup.closure_induction (p := fun x _ ↦ ‖x‖ ≤ c) ?_ (by simpa using hc)
    (fun _ _ _ _ hx hy ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy))
    (fun _ _ hx ↦ by rwa [norm_neg]) (mvMahlerCoeff_mul_mem_closure f g γ)
  rintro _ ⟨α, β, hα, hβ, hγ, rfl⟩
  exact h α β hα hβ hγ

/-- **Weighted estimate for products.** For radii `ρᵢ ≥ 1`, the weighted Mahler coefficient
`‖a_γ(f g)‖ ρ ^ γ` is bounded by any bound on the products `‖a_α(f)‖ ρ ^ α ‖a_β(g)‖ ρ ^ β` with
`α, β ≤ γ ≤ α + β`. -/
theorem norm_mvMahlerCoeff_mul_mul_prod_pow_le {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i)
    {f g : (ι → ℤ_[p]) → R} {γ : ι → ℕ} {c : ℝ}
    (h : ∀ α β, α ≤ γ → β ≤ γ → γ ≤ α + β →
      ‖mvMahlerCoeff f α‖ * (∏ i, ρ i ^ α i) * (‖mvMahlerCoeff g β‖ * ∏ i, ρ i ^ β i) ≤ c) :
    ‖mvMahlerCoeff (f * g) γ‖ * ∏ i, ρ i ^ γ i ≤ c := by
  have hw : 0 < ∏ i, ρ i ^ γ i := prod_pos fun i _ ↦ pow_pos (zero_lt_one.trans_le (hρ i)) _
  rw [← le_div_iff₀ hw]
  refine norm_mvMahlerCoeff_mul_le fun α β hα hβ hγ ↦ ?_
  rw [le_div_iff₀ hw]
  calc ‖mvMahlerCoeff f α * mvMahlerCoeff g β‖ * ∏ i, ρ i ^ γ i
      ≤ ‖mvMahlerCoeff f α‖ * ‖mvMahlerCoeff g β‖ *
          ((∏ i, ρ i ^ α i) * ∏ i, ρ i ^ β i) :=
        mul_le_mul (norm_mul_le _ _)
          (prod_pow_le_prod_pow_mul_prod_pow (fun i _ ↦ hρ i) fun i _ ↦ hγ i) hw.le (by positivity)
    _ = ‖mvMahlerCoeff f α‖ * (∏ i, ρ i ^ α i) * (‖mvMahlerCoeff g β‖ * ∏ i, ρ i ^ β i) := by
        ring
    _ ≤ c := h α β hα hβ hγ

/-- **Decay of products.** For radii `ρᵢ ≥ 1`, if the weighted Mahler coefficients
`‖a_α(f)‖ ρ ^ α` and `‖a_β(g)‖ ρ ^ β` tend to zero, then so do those of the product `f g`. -/
theorem tendsto_norm_mvMahlerCoeff_mul_mul_prod_pow {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i)
    {f g : (ι → ℤ_[p]) → R}
    (hf : Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0))
    (hg : Tendsto (fun β ↦ ‖mvMahlerCoeff g β‖ * ∏ i, ρ i ^ β i) cofinite (𝓝 0)) :
    Tendsto (fun γ ↦ ‖mvMahlerCoeff (f * g) γ‖ * ∏ i, ρ i ^ γ i) cofinite (𝓝 0) := by
  set u := fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i
  set v := fun β ↦ ‖mvMahlerCoeff g β‖ * ∏ i, ρ i ^ β i
  have hu (α) : 0 ≤ u α := norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ f α
  have hv (β) : 0 ≤ v β := norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ g β
  obtain ⟨A, hA⟩ := hf.bddAbove_range_of_cofinite
  obtain ⟨B, hB⟩ := hg.bddAbove_range_of_cofinite
  -- Both weighted coefficient families are bounded by `M > 0`.
  set M := max A B + 1
  have hM : 0 < M := by
    have := (hu 0).trans (hA ⟨0, rfl⟩)
    positivity
  have huM (α) : u α ≤ M :=
    (hA ⟨α, rfl⟩).trans (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)
  have hvM (β) : v β ≤ M :=
    (hB ⟨β, rfl⟩).trans (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one)
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  -- Outside the finitely many `α` (resp. `β`) where `u α ≥ δ` (resp. `v β ≥ δ`), the products of
  -- weighted coefficients are at most `δ M < ε`; the remaining `γ ≤ α + β` are finitely many.
  set δ := ε / (2 * M)
  have hδ : 0 < δ := by positivity
  have hδM : δ * M < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hSf : {α | δ ≤ u α}.Finite := by
    simpa [not_lt] using eventually_cofinite.1 (hf.eventually (gt_mem_nhds hδ))
  have hSg : {β | δ ≤ v β}.Finite := by
    simpa [not_lt] using eventually_cofinite.1 (hg.eventually (gt_mem_nhds hδ))
  refine eventually_cofinite.2 <| (hSf.biUnion fun α _ ↦ hSg.biUnion fun β _ ↦
    Set.Finite.pi (t := fun i ↦ Set.Iic ((α + β) i)) fun i ↦ Set.finite_Iic _).subset
      fun γ hγ ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const, exists_prop]
  by_contra hbad
  simp only [not_exists, not_and] at hbad
  refine hγ ((Real.norm_of_nonneg (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _ γ)).trans_lt
    (lt_of_le_of_lt (norm_mvMahlerCoeff_mul_mul_prod_pow_le hρ fun α β _ _ hαβ ↦ ?_) hδM))
  by_cases hα : δ ≤ u α
  · have hβ : v β < δ := not_le.1 fun hβ ↦ hbad α hα β hβ hαβ
    calc u α * v β ≤ M * δ := mul_le_mul (huM α) hβ.le (hv β) hM.le
      _ = δ * M := mul_comm _ _
  · exact mul_le_mul (not_le.1 hα).le (hvM β) (hv β) hδ.le

end Norm

/-! ### Weighted coefficient conditions under sums -/

section Weighted

variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ρ : ι → ℝ}

private theorem norm_mvMahlerCoeff_add_mul_prod_pow_le (hρ : ∀ i, 1 ≤ ρ i)
    (f g : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    ‖mvMahlerCoeff (f + g) α‖ * ∏ i, ρ i ^ α i ≤
      max (‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) (‖mvMahlerCoeff g α‖ * ∏ i, ρ i ^ α i) := by
  have hw := prod_radius_pow_nonneg hρ α
  rw [← max_mul_of_nonneg _ _ hw, mvMahlerCoeff_add]
  exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw

private theorem tendsto_norm_mvMahlerCoeff_add_mul_prod_pow (hρ : ∀ i, 1 ≤ ρ i)
    {f g : (ι → ℤ_[p]) → E}
    (hf : Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0))
    (hg : Tendsto (fun α ↦ ‖mvMahlerCoeff g α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0)) :
    Tendsto (fun α ↦ ‖mvMahlerCoeff (f + g) α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0) :=
  squeeze_zero (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _)
    (fun α ↦ (norm_mvMahlerCoeff_add_mul_prod_pow_le hρ f g α).trans
      (max_le_add_of_nonneg (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ f α)
        (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ g α)))
    (by simpa using hf.add hg)

omit [IsUltrametricDist E] in
/-- The weighted Mahler coefficients of a function with a single nonzero Mahler coefficient tend
to zero. -/
private theorem tendsto_norm_mvMahlerCoeff_mul_prod_pow_of_eq_zero {f : (ι → ℤ_[p]) → E}
    (α₀ : ι → ℕ) (hf : ∀ α, α ≠ α₀ → mvMahlerCoeff f α = 0) :
    Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0) :=
  tendsto_const_nhds.congr' <| eventually_cofinite.2 <|
    (Set.finite_singleton α₀).subset fun α hα ↦ by_contra fun hne ↦ hα (by simp [hf α hne])

end Weighted

/-! ### The algebra of binomial-analytic functions -/

section Subalgebra

variable {𝕜 Λ : Type*} [CommSemiring 𝕜] [NormedRing Λ] [IsUltrametricDist Λ] [Algebra 𝕜 Λ]

variable (p 𝕜 Λ) in
/-- The **binomial-analytic functions of radius `ρ`** on `ℤ_pᶥ`: the continuous functions
`f : ℤ_pᶥ → Λ` whose Mahler coefficients satisfy `‖a_α(f)‖ ∏ᵢ ρᵢ ^ αᵢ → 0`. For radii `ρᵢ ≥ 1`
and a `𝕜`-algebra `Λ` they form a `𝕜`-subalgebra of `C(ℤ_pᶥ, Λ)`. -/
def binomialAnalyticSubalgebra (ρ : ι → ℝ) (hρ : ∀ i, 1 ≤ ρ i) :
    Subalgebra 𝕜 C(ι → ℤ_[p], Λ) where
  carrier := {f | Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0)}
  mul_mem' hf hg := tendsto_norm_mvMahlerCoeff_mul_mul_prod_pow hρ hf hg
  add_mem' hf hg := tendsto_norm_mvMahlerCoeff_add_mul_prod_pow hρ hf hg
  algebraMap_mem' c := by
    have hc : ⇑(algebraMap 𝕜 C(ι → ℤ_[p], Λ) c) = fun _ ↦ algebraMap 𝕜 Λ c := by
      ext x
      simp
    rw [Set.mem_ofPred_eq, hc]
    exact tendsto_norm_mvMahlerCoeff_mul_prod_pow_of_eq_zero 0 fun α hα ↦ by
      simp [hα]

variable {ρ σ : ι → ℝ} {hρ : ∀ i, 1 ≤ ρ i} {hσ : ∀ i, 1 ≤ σ i}

@[simp]
theorem mem_binomialAnalyticSubalgebra {f : C(ι → ℤ_[p], Λ)} :
    f ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ ↔
      Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0) :=
  Iff.rfl

/-- The binomial-analytic condition becomes stronger as the radii grow. -/
theorem binomialAnalyticSubalgebra_anti (h : ρ ≤ σ) :
    binomialAnalyticSubalgebra p 𝕜 Λ σ hσ ≤ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ := fun _ hf ↦
  squeeze_zero (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _)
    (norm_mvMahlerCoeff_mul_prod_pow_le_of_le hρ h _) hf

/-- A single Mahler term `x ↦ (∏ᵢ (xᵢ choose αᵢ)) • a` is binomial-analytic of every radius. -/
theorem mvMahlerTerm_mem_binomialAnalyticSubalgebra [Module ℤ_[p] Λ] [IsBoundedSMul ℤ_[p] Λ]
    (a : Λ) (α : ι → ℕ) : mvMahlerTerm a α ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ :=
  tendsto_norm_mvMahlerCoeff_mul_prod_pow_of_eq_zero α fun γ hγ ↦ by
    simp [mvMahlerCoeff_mvMahlerTerm, hγ]

end Subalgebra

/-! ### The ring of integral binomial-analytic functions -/

section Subring

variable {R : Type*} [NormedRing R] [NormOneClass R] [IsUltrametricDist R]

variable (p R) in
/-- The **integral binomial-analytic functions of radius `ρ`** on `ℤ_pᶥ`: the continuous functions
`f : ℤ_pᶥ → R` whose Mahler coefficients satisfy `‖a_α(f)‖ ∏ᵢ ρᵢ ^ αᵢ ≤ 1` for every `α` and
`‖a_α(f)‖ ∏ᵢ ρᵢ ^ αᵢ → 0`. For radii `ρᵢ ≥ 1` they form a subring of `C(ℤ_pᶥ, R)`, whose
elements take values in the closed unit ball of `R`. -/
def integralBinomialAnalyticSubring (ρ : ι → ℝ) (hρ : ∀ i, 1 ≤ ρ i) :
    Subring C(ι → ℤ_[p], R) where
  carrier := {f | (∀ α, ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i ≤ 1) ∧
    Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0)}
  mul_mem' hf hg :=
    ⟨fun _ ↦ norm_mvMahlerCoeff_mul_mul_prod_pow_le hρ fun α β _ _ _ ↦
      (mul_le_mul (hf.1 α) (hg.1 β) (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _ β)
        zero_le_one).trans_eq (one_mul 1),
      tendsto_norm_mvMahlerCoeff_mul_mul_prod_pow hρ hf.2 hg.2⟩
  one_mem' := by
    have h1 : ⇑(1 : C(ι → ℤ_[p], R)) = fun _ ↦ 1 := FunLike.coe_one
    refine ⟨fun α ↦ ?_, h1 ▸ tendsto_norm_mvMahlerCoeff_mul_prod_pow_of_eq_zero 0 fun α hα ↦ by
      simp [hα]⟩
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    · simp [h1, hα]
  add_mem' hf hg := ⟨fun α ↦ (norm_mvMahlerCoeff_add_mul_prod_pow_le hρ _ _ α).trans
    (max_le (hf.1 α) (hg.1 α)), tendsto_norm_mvMahlerCoeff_add_mul_prod_pow hρ hf.2 hg.2⟩
  zero_mem' := by simp [mvMahlerCoeff_def, tendsto_const_nhds]
  neg_mem' {f} hf := by
    have h (α : ι → ℕ) : ‖mvMahlerCoeff (⇑(-f)) α‖ = ‖mvMahlerCoeff f α‖ := by
      rw [FunLike.coe_neg, ← neg_one_zsmul, mvMahlerCoeff_smul, neg_one_zsmul, norm_neg]
    simpa only [Set.mem_ofPred_eq, h] using hf

variable {ρ σ : ι → ℝ} {hρ : ∀ i, 1 ≤ ρ i} {hσ : ∀ i, 1 ≤ σ i}

@[simp]
theorem mem_integralBinomialAnalyticSubring {f : C(ι → ℤ_[p], R)} :
    f ∈ integralBinomialAnalyticSubring p R ρ hρ ↔
      (∀ α, ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i ≤ 1) ∧
        Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i) cofinite (𝓝 0) :=
  Iff.rfl

/-- The integral binomial-analytic condition becomes stronger as the radii grow. -/
theorem integralBinomialAnalyticSubring_anti (h : ρ ≤ σ) :
    integralBinomialAnalyticSubring p R σ hσ ≤ integralBinomialAnalyticSubring p R ρ hρ := by
  intro f hf
  have hle := norm_mvMahlerCoeff_mul_prod_pow_le_of_le hρ h f
  exact ⟨fun α ↦ (hle α).trans (hf.1 α),
    squeeze_zero (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ f) hle hf.2⟩

/-- Integral binomial-analytic functions are stable under multiplication by constants of norm at
most `1`. -/
theorem smul_mem_integralBinomialAnalyticSubring {c : R} (hc : ‖c‖ ≤ 1)
    {f : C(ι → ℤ_[p], R)} (hf : f ∈ integralBinomialAnalyticSubring p R ρ hρ) :
    c • f ∈ integralBinomialAnalyticSubring p R ρ hρ := by
  have h (α : ι → ℕ) : ‖mvMahlerCoeff (⇑(c • f)) α‖ * ∏ i, ρ i ^ α i ≤
      ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i := by
    rw [FunLike.coe_smul, mvMahlerCoeff_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hc)) (prod_radius_pow_nonneg hρ α)
  exact ⟨fun α ↦ (h α).trans (hf.1 α),
    squeeze_zero (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _) h hf.2⟩

/-- Integral binomial-analytic functions take values in the closed unit ball. -/
theorem norm_le_one_of_mem_integralBinomialAnalyticSubring {f : C(ι → ℤ_[p], R)}
    (hf : f ∈ integralBinomialAnalyticSubring p R ρ hρ) : ‖f‖ ≤ 1 :=
  norm_le_of_forall_norm_mvMahlerCoeff_le fun α ↦ (le_mul_of_one_le_right
    (norm_nonneg _) (one_le_prod₀ fun i _ ↦ one_le_pow₀ (hρ i))).trans (hf.1 α)

/-- The integral binomial-analytic functions of radius `ρ` are binomial-analytic of radius `ρ`,
as a subring of the `𝕜`-algebra of binomial-analytic functions for any commutative ring `𝕜`. -/
theorem integralBinomialAnalyticSubring_le_binomialAnalyticSubalgebra_toSubring
    (𝕜 : Type*) [CommRing 𝕜] [Algebra 𝕜 R] :
    integralBinomialAnalyticSubring p R ρ hρ ≤ (binomialAnalyticSubalgebra p 𝕜 R ρ hρ).toSubring :=
  fun _ hf ↦ hf.2

variable [Module ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]

/-- A single Mahler term `x ↦ (∏ᵢ (xᵢ choose αᵢ)) • a` is integral binomial-analytic of radius
`ρ` exactly when `‖a‖ ∏ᵢ ρᵢ ^ αᵢ ≤ 1`. -/
theorem mvMahlerTerm_mem_integralBinomialAnalyticSubring_iff (a : R) (α : ι → ℕ) :
    mvMahlerTerm a α ∈ integralBinomialAnalyticSubring p R ρ hρ ↔
      ‖a‖ * ∏ i, ρ i ^ α i ≤ 1 := by
  refine ⟨fun h ↦ by simpa using h.1 α, fun h ↦ ⟨fun γ ↦ ?_,
    tendsto_norm_mvMahlerCoeff_mul_prod_pow_of_eq_zero α fun γ hγ ↦ by
      simp [mvMahlerCoeff_mvMahlerTerm, hγ]⟩⟩
  rcases eq_or_ne γ α with rfl | hγ
  · simpa using h
  · simp [mvMahlerCoeff_mvMahlerTerm, hγ]

end Subring

end TauCeti.PadicInt
