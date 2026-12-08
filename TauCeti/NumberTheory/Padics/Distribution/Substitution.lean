/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Substituting an integral restricted series into a module-valued restricted series

Let `E` be a complete ultrametric normed `ℤ_p`-module on which `ℤ_p` acts contractively, and let
`c : ℕ → E` tend to zero, so that `f(y) = ∑ₖ yᵏ • cₖ` is a restricted series on the closed unit
disc `ℤ_p` with coefficients in `E`. Let `G = ∑ₙ gₙ Xⁿ` be a power series over `ℤ_p` whose
coefficients tend to zero, so that `G` maps `ℤ_p` to itself. Then `f ∘ G` is again a restricted
series with coefficients in `E`: its `n`-th coefficient is

`(f ∘ G)ₙ = ∑ₖ [Xⁿ] (Gᵏ) • cₖ`   (`PowerSeries.substCoeff G c n`),

these coefficients tend to zero (`PowerSeries.tendsto_substCoeff`), and at every `w ∈ ℤ_p`

`∑ₙ wⁿ • (f ∘ G)ₙ = ∑ₖ G(w)ᵏ • cₖ = f (G w)`   (`PowerSeries.hasSum_pow_smul_substCoeff`).

The coefficients `[Xⁿ] (Gᵏ)` lie in `ℤ_p`, so they have norm at most one, and for each fixed `k`
they tend to zero in `n`. Hence the double family `[Xⁿ] (Gᵏ) • cₖ` tends to zero along the cofinite
filter of `ℕ × ℕ`, and in the complete ultrametric module `E` it can be summed in either order.
Summing over `n` first evaluates `Gᵏ` at `w`, which is `G(w)ᵏ` because evaluation of restricted
series is multiplicative (`PowerSeries.IsRestricted.evalAt_mul`).

The coefficient module `E` is only a `ℤ_p`-module, and need not be commutative or even a ring:
this is the form in which the substitution acts on the power series of the analytic stages
`TauCeti.AnalyticStage p h E`, whose coefficients lie in such a module. It changes the coordinate
of a disc by an integral analytic map, as in the passage between the multiplicative coordinate
`1 + pᵐ w` and the logarithmic coordinate `log (1 + pᵐ w) / pᵐ` on the principal units of `ℤ_p`.

## Main definitions

* `PowerSeries.substCoeff G c`: the coefficients of `∑ₖ Gᵏ • cₖ`.

## Main results

* `PowerSeries.norm_substCoeff_le`: a uniform bound on the `cₖ` bounds the new coefficients.
* `PowerSeries.tendsto_substCoeff`: the new coefficients tend to zero.
* `PowerSeries.hasSum_pow_smul_substCoeff`: the new series evaluates to `∑ₖ G(w)ᵏ • cₖ`.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
-/

public section

open Filter Topology

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E]

/-- The coefficients of the substitution of `G ∈ ℤ_p⟦X⟧` into the `E`-valued series
`∑ₖ cₖ Xᵏ`: the `n`-th coefficient of `∑ₖ Gᵏ • cₖ` is `∑ₖ [Xⁿ] (Gᵏ) • cₖ`. -/
noncomputable def substCoeff (G : ℤ_[p]⟦X⟧) (c : ℕ → E) (n : ℕ) : E :=
  ∑' k, coeff n (G ^ k) • c k

theorem substCoeff_def (G : ℤ_[p]⟦X⟧) (c : ℕ → E) (n : ℕ) :
    G.substCoeff c n = ∑' k, coeff n (G ^ k) • c k :=
  (rfl)

variable [IsBoundedSMul ℤ_[p] E]

/-- Every term `[Xⁿ] (Gᵏ) • cₖ` has norm at most `‖cₖ‖`, since `ℤ_p` lies in the unit ball. -/
private theorem norm_coeff_pow_smul_le (G : ℤ_[p]⟦X⟧) (c : ℕ → E) (n k : ℕ) :
    ‖coeff n (G ^ k) • c k‖ ≤ ‖c k‖ :=
  (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _))

/-- The coefficients of a series over `ℤ_p` restricted at the unit radius tend to zero. -/
private theorem tendsto_coeff_of_isRestricted {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) :
    Tendsto (fun n ↦ coeff n G) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using (isRestricted_iff 1 G).mp hG

/-- **Joint decay.** If `G` is restricted at the unit radius and `cₖ → 0`, then
`[Xⁿ] (Gᵏ) • cₖ` tends to zero along the cofinite filter of `ℕ × ℕ`. -/
private theorem tendsto_coeff_pow_smul {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) {c : ℕ → E}
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun kn : ℕ × ℕ ↦ coeff kn.2 (G ^ kn.1) • c kn.1) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((NormedAddGroup.tendsto_nhds_zero.mp hc) ε hε)
  -- For each of the finitely many `k < K`, only finitely many `n` give a large term.
  have hfin : ∀ k, {n | ¬‖coeff n (G ^ k) • c k‖ < ε}.Finite := fun k ↦ by
    have hGk : (G ^ k).IsRestricted 1 := Subring.pow_mem (IsRestricted.subring 1) hG k
    have ht : Tendsto (fun n ↦ coeff n (G ^ k) • c k) cofinite (𝓝 0) := by
      simpa using (tendsto_coeff_of_isRestricted hGk).smul_const (c k)
    exact eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp ht ε hε)
  refine eventually_cofinite.mpr <| ((Set.finite_lt_nat K).biUnion fun k _ ↦
    (hfin k).image (Prod.mk k)).subset fun kn hkn ↦ ?_
  have hk : kn.1 < K := not_le.mp fun hk ↦ hkn ((norm_coeff_pow_smul_le G c _ _).trans_lt (hK _ hk))
  exact Set.mem_biUnion hk ⟨kn.2, hkn, rfl⟩

variable [IsUltrametricDist E]

/-- A uniform bound `‖cₖ‖ ≤ C` bounds every coefficient of the substituted series by `C`. -/
theorem norm_substCoeff_le (G : ℤ_[p]⟦X⟧) {c : ℕ → E} {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ k, ‖c k‖ ≤ C) (n : ℕ) : ‖G.substCoeff c n‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun k ↦
    (norm_coeff_pow_smul_le G c n k).trans (hc k)

/-- **The substituted coefficients tend to zero.** If `G ∈ ℤ_p⟦X⟧` is restricted at the unit
radius and `cₖ → 0`, then the coefficients `∑ₖ [Xⁿ] (Gᵏ) • cₖ` of `∑ₖ Gᵏ • cₖ` tend to zero. -/
theorem tendsto_substCoeff {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) {c : ℕ → E}
    (hc : Tendsto c atTop (𝓝 0)) : Tendsto (G.substCoeff c) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  -- Only finitely many terms of the double family have norm at least `ε / 2`; beyond the largest
  -- column index among them, every term of the column is smaller.
  have hbad := eventually_cofinite.mp
    (NormedAddGroup.tendsto_nhds_zero.mp (tendsto_coeff_pow_smul hG hc) (ε / 2) (half_pos hε))
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [(hbad.image Prod.snd).eventually_cofinite_notMem] with n hn
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le
    fun k ↦ ?_).trans_lt (half_lt_self hε)
  by_contra hlt
  exact hn ⟨(k, n), fun h ↦ hlt h.le, rfl⟩

variable [CompleteSpace E]

/-- **Evaluation of the substituted series.** If `G ∈ ℤ_p⟦X⟧` is restricted at the unit radius
and `cₖ → 0`, then at every `w ∈ ℤ_p` the series `∑ₙ wⁿ • (∑ₖ [Xⁿ] (Gᵏ) • cₖ)` converges to
`∑ₖ G(w)ᵏ • cₖ`, the value of `∑ₖ yᵏ • cₖ` at `y = G(w)`. -/
theorem hasSum_pow_smul_substCoeff {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) {c : ℕ → E}
    (hc : Tendsto c atTop (𝓝 0)) (w : ℤ_[p]) :
    HasSum (fun n ↦ w ^ n • G.substCoeff c n) (∑' k, G.evalAt w ^ k • c k) := by
  set F : ℕ × ℕ → E := fun kn ↦ w ^ kn.2 • (coeff kn.2 (G ^ kn.1) • c kn.1) with hF
  have hFt : Tendsto F cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun kn ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_coeff_pow_smul hG hc))
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _))
  have hFs : HasSum F (∑' kn, F kn) :=
    (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hFt).hasSum
  have hw : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
  -- Summing each row `k` evaluates `Gᵏ` at `w`.
  have hrow : ∀ k, HasSum (fun n ↦ F (k, n)) (G.evalAt w ^ k • c k) := fun k ↦ by
    have hGk : (G ^ k).IsRestricted 1 := Subring.pow_mem (IsRestricted.subring 1) hG k
    have hev : (G ^ k).evalAt w = G.evalAt w ^ k := by
      simpa using map_pow (IsRestricted.evalAtHom ℤ_[p] hw) ⟨G, hG⟩ k
    rw [← hev]
    refine ((hGk.hasSum_evalAt hw).smul_const (c k)).congr_fun fun n ↦ ?_
    simp only [hF, smul_eq_mul, mul_comm (coeff n (G ^ k)), mul_smul]
  -- Summing each column `n` gives `wⁿ` times the substituted coefficient.
  have hcol : ∀ n, HasSum (fun k ↦ F (k, n)) (w ^ n • G.substCoeff c n) := fun n ↦ by
    have hs : Summable fun k ↦ coeff n (G ^ k) • c k :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [Nat.cofinite_eq_atTop]
        exact squeeze_zero_norm (norm_coeff_pow_smul_le G c n)
          (tendsto_zero_iff_norm_tendsto_zero.mp hc)
    exact hs.hasSum.const_smul (w ^ n)
  have h₁ := hFs.prod_fiberwise hrow
  have h₂ := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hFs).prod_fiberwise hcol
  rwa [← h₁.tsum_eq] at h₂

end PowerSeries
