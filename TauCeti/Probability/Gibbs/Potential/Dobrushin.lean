/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.Specification
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Dobrushin's criterion for a potential

The oscillation `δ(Φ_B) = sup_{ω, ω'} |Φ_B(ω) - Φ_B(ω')|` of the energy of a finite set `B` of
sites bounds how much the single-site Gibbs kernels of a potential `Φ` depend on the boundary
condition. Changing the boundary condition only at the site `j` changes the energy
`H_{i}(τ ω_{{i}ᶜ})` of every spin `τ` at `i` by at most `∑_{B ∋ i, j} δ(Φ_B)`, since only the
sets containing both `i` and `j` see the change. Tilting a finite Boltzmann law by energies that
move by at most `c` moves the mass of every event by at most `c / 2`, so Dobrushin's
interdependence coefficient of the Gibbs kernels satisfies `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`.

## Main definitions

* `TauCeti.Potential.osc Φ B`: the oscillation `δ(Φ_B)` of the energy of `B`.

## Main results

* `TauCeti.abs_div_add_sub_div_add_le`: proportions `a / (a + b)` of weights moved by factors
  at most `exp c` move by at most `c / 2`.
* `TauCeti.abs_sum_indicator_exp_neg_div_sub_le`: the tilt bound. If two energy functions on a
  finite set differ by at most `c` everywhere, their Boltzmann laws give every event masses that
  differ by at most `c / 2`.
* `TauCeti.Potential.toReal_gibbsDistribution_singleton_apply_setOf_mem`: the law of the spin at
  `i` under the single-site Gibbs distribution at `i` is the Boltzmann law of the energies
  `H_{i}(update ω i s)`.
* `TauCeti.Potential.abs_hamiltonian_singleton_sub_le`: changing a configuration only at `j`
  moves `H_{i}` by at most `∑_{B ∋ i, j} δ(Φ_B)`.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`: the oscillation bound
  `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)` for an absolutely summable potential.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_self`: `c_{ii} = 0`.
* `TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`: the row sums
  `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`.
* `TauCeti.Potential.existsUnique_isGibbs_gibbsSpecification_of_osc`: an absolutely summable
  potential with `sup_i ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 1` has exactly one Gibbs probability
  measure.

## Implementation notes

Friedli and Velenik prove the `ℓ¹` form `∑_{B ∋ i, j} δ(Φ_B)` of the oscillation bound. Their
coefficient is twice the total variation coefficient `dobrushinCoeff`, so the bound here is the
half of theirs. The tilt bound is proved through the sigmoid: writing the mass of an event `A` as
`a / (a + b)` with `a` and `b` the Boltzmann weights of `A` and `Aᶜ`, it is
`sigmoid (log a - log b)`, the logarithms move by at most `c` each, and the sigmoid is
`1/4`-Lipschitz. Friedli and Velenik's sharper `tanh (c / 2)` is not needed for the
uniqueness criterion.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.35.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2nd ed., 2011, Proposition
  8.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Real
open scoped ENNReal

namespace TauCeti

/-! ### Tilting a finite Boltzmann law -/

/-- **The two-point tilt bound.** If the nonnegative weights `a'` and `b'` are within a factor
`exp c` of `a` and `b`, the proportions `a / (a + b)` and `a' / (a' + b')` differ by at most
`c / 2`. Where both weights are positive the proportion is `sigmoid (log a - log b)`, and the
sigmoid is `1/4`-Lipschitz. -/
theorem abs_div_add_sub_div_add_le {a b a' b' c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (hc : 0 ≤ c) (h₁ : a' ≤ exp c * a) (h₂ : a ≤ exp c * a')
    (h₃ : b' ≤ exp c * b) (h₄ : b ≤ exp c * b') :
    |a / (a + b) - a' / (a' + b')| ≤ c / 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : a' = 0 := le_antisymm (by simpa using h₁) ha'
    simp only [zero_div, sub_self, abs_zero]
    positivity
  have ha'pos : 0 < a' := by nlinarith [exp_pos c]
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : b' = 0 := le_antisymm (by simpa using h₃) hb'
    simp only [add_zero, div_self ha.ne', div_self ha'pos.ne', sub_self, abs_zero]
    positivity
  have hb'pos : 0 < b' := by nlinarith [exp_pos c]
  -- The sigmoid is `1/4`-Lipschitz, since its derivative `σ (1 - σ)` is at most `1/4`.
  have hσ (x y : ℝ) : |sigmoid x - sigmoid y| ≤ |x - y| / 4 := by
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := sigmoid) (C := 4⁻¹) (fun z _ ↦ (hasDerivAt_sigmoid z).hasDerivWithinAt)
      (fun z _ ↦ ?_) (mem_univ y) (mem_univ x)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      linarith
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sigmoid_nonneg z) (sub_nonneg.2 (sigmoid_le_one z)))]
      nlinarith [sq_nonneg (sigmoid z - 1 / 2)]
  -- Weights within a factor `exp c` have logarithms within `c`.
  have hlog {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u') (h₁ : u' ≤ exp c * u)
      (h₂ : u ≤ exp c * u') : |log u - log u'| ≤ c := by
    have h₁' := log_le_log hu' h₁
    have h₂' := log_le_log hu h₂
    rw [log_mul (exp_pos c).ne' hu.ne', log_exp] at h₁'
    rw [log_mul (exp_pos c).ne' hu'.ne', log_exp] at h₂'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hfrac {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : u / (u + v) = sigmoid (log u - log v) := by
    rw [← log_div hu.ne' hv.ne', sigmoid_log (div_pos hu hv)]
    field_simp
    ring
  rw [hfrac ha hb, hfrac ha'pos hb'pos]
  refine (hσ _ _).trans ?_
  have h₅ := hlog ha ha'pos h₁ h₂
  have h₆ := hlog hb hb'pos h₃ h₄
  have : |log a - log b - (log a' - log b')| ≤ 2 * c := by
    rw [abs_le] at h₅ h₆ ⊢
    constructor <;> linarith
  linarith

/-- **The tilt bound.** If two energy functions `E` and `E'` on a finite set differ by at most
`c` everywhere, their Boltzmann laws `exp (-E) / ∑ exp (-E)` and `exp (-E') / ∑ exp (-E')` give
every event `A` masses that differ by at most `c / 2`. -/
theorem abs_sum_indicator_exp_neg_div_sub_le {S : Type*} [Fintype S] (A : Set S) {E E' : S → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ s, |E s - E' s| ≤ c) :
    |(∑ s, A.indicator (fun s ↦ exp (-E s)) s) / ∑ s, exp (-E s) -
        (∑ s, A.indicator (fun s ↦ exp (-E' s)) s) / ∑ s, exp (-E' s)| ≤ c / 2 := by
  -- Split each total weight into the weights of `A` and `Aᶜ`.
  have hsplit (F : S → ℝ) : ∑ s, exp (-F s) =
      ∑ s, A.indicator (fun s ↦ exp (-F s)) s + ∑ s, Aᶜ.indicator (fun s ↦ exp (-F s)) s := by
    rw [← Finset.sum_add_distrib]
    simp only [indicator_self_add_compl_apply]
  have hmono (T : Set S) {F G : S → ℝ} (hFG : ∀ s, F s - G s ≤ c) :
      ∑ s, T.indicator (fun s ↦ exp (-G s)) s ≤
        exp c * ∑ s, T.indicator (fun s ↦ exp (-F s)) s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hs : s ∈ T
    · simp only [indicator_of_mem hs, ← exp_add]
      exact exp_le_exp.2 (by linarith [hFG s])
    · simp [indicator_of_notMem hs]
  have hEE' (s : S) : E s - E' s ≤ c := (abs_le.1 (h s)).2
  have hE'E (s : S) : E' s - E s ≤ c := by linarith [(abs_le.1 (h s)).1]
  have hnn (T : Set S) (F : S → ℝ) : 0 ≤ ∑ s, T.indicator (fun s ↦ exp (-F s)) s :=
    Finset.sum_nonneg fun s _ ↦ indicator_nonneg (fun _ _ ↦ (exp_pos _).le) s
  rw [hsplit E, hsplit E']
  exact abs_div_add_sub_div_add_le (hnn _ _) (hnn _ _) (hnn _ _) (hnn _ _) hc (hmono A hEE')
    (hmono A hE'E) (hmono Aᶜ hEE') (hmono Aᶜ hE'E)

namespace Potential

variable {I S : Type*} (Φ : Potential I S)

/-! ### The oscillation of a potential -/

/-- The oscillation `δ(Φ_B) = sup_{ω, ω'} |Φ_B(ω) - Φ_B(ω')|` of the energy of a finite set `B`
of sites, `0` where the energy is unbounded. -/
def osc (B : Finset I) : ℝ :=
  ⨆ ω : (I → S) × (I → S), |Φ B ω.1 - Φ B ω.2|

theorem osc_def (B : Finset I) : Φ.osc B = ⨆ ω : (I → S) × (I → S), |Φ B ω.1 - Φ B ω.2| :=
  (rfl)

theorem osc_nonneg (B : Finset I) : 0 ≤ Φ.osc B :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

section Finite

variable [Finite S]

private theorem abs_sub_le_two_mul_supNorm (B : Finset I) (ω ω' : I → S) :
    |Φ B ω - Φ B ω'| ≤ 2 * Φ.supNorm B := by
  have h₁ := Φ.abs_apply_le_supNorm (Φ.bddAbove_range_abs_apply B) ω
  have h₂ := Φ.abs_apply_le_supNorm (Φ.bddAbove_range_abs_apply B) ω'
  linarith [abs_sub (Φ B ω) (Φ B ω')]

/-- Two configurations give the energy of `B` values at distance at most `δ(Φ_B)`. -/
theorem abs_sub_le_osc (B : Finset I) (ω ω' : I → S) : |Φ B ω - Φ B ω'| ≤ Φ.osc B :=
  le_ciSup (f := fun ω : (I → S) × (I → S) ↦ |Φ B ω.1 - Φ B ω.2|)
    ⟨2 * Φ.supNorm B, by
      rintro _ ⟨p, rfl⟩
      exact Φ.abs_sub_le_two_mul_supNorm B p.1 p.2⟩ (ω, ω')

/-- The oscillation of the energy of `B` is at most twice its sup norm. -/
theorem osc_le_two_mul_supNorm (B : Finset I) : Φ.osc B ≤ 2 * Φ.supNorm B :=
  Real.iSup_le (fun p ↦ Φ.abs_sub_le_two_mul_supNorm B p.1 p.2)
    (mul_nonneg zero_le_two (Φ.supNorm_nonneg B))

variable {Φ}

/-- For an absolutely summable potential, the oscillations of the energies of the sets
containing a site are summable. -/
theorem IsAbsSummable.summable_osc (hΦ : Φ.IsAbsSummable) (i : I) :
    Summable fun B : {B : Finset I | i ∈ B} ↦ Φ.osc B :=
  Summable.of_nonneg_of_le (fun _ ↦ Φ.osc_nonneg _) (fun B ↦ Φ.osc_le_two_mul_supNorm B)
    ((Φ.isAbsSummable_iff.1 hΦ i).mul_left 2)

private theorem IsAbsSummable.summable_indicator_osc (hΦ : Φ.IsAbsSummable) (i j : I) :
    Summable ({B : Finset I | i ∈ B ∧ j ∈ B}.indicator Φ.osc) :=
  Summable.of_nonneg_of_le (fun _ ↦ indicator_nonneg (fun _ _ ↦ Φ.osc_nonneg _) _)
    (fun _ ↦ indicator_le_indicator_of_subset
      (show {B : Finset I | i ∈ B ∧ j ∈ B} ⊆ {B | i ∈ B} from fun _ hB ↦ hB.1)
      (fun _ ↦ Φ.osc_nonneg _) _)
    (summable_subtype_iff_indicator.1 (hΦ.summable_osc i))

/-- **Changing a configuration at one site.** For an absolutely summable potential and two
configurations that agree off `j`, the Hamiltonians in `{i}` differ by at most
`∑_{B ∋ i, j} δ(Φ_B)`: the energies of the sets not containing `j` do not change. -/
theorem abs_hamiltonian_singleton_sub_le (hΦ : Φ.IsAbsSummable) (i : I) {j : I} {x y : I → S}
    (h : ∀ k, k ≠ j → x k = y k) :
    |Φ.hamiltonian {i} x - Φ.hamiltonian {i} y| ≤
      ∑' B : {B : Finset I | i ∈ B ∧ j ∈ B}, Φ.osc B := by
  set t := {B : Finset I | i ∈ B ∧ j ∈ B}
  have hx := (hasSum_subtype_iff_indicator (f := fun B ↦ Φ B x)).1
    (hΦ.hasSum_hamiltonian Φ.bddAbove_range_abs_apply {i} x)
  have hy := (hasSum_subtype_iff_indicator (f := fun B ↦ Φ B y)).1
    (hΦ.hasSum_hamiltonian Φ.bddAbove_range_abs_apply {i} y)
  rw [tsum_subtype]
  refine (hx.sub hy).norm_le_of_bounded (hΦ.summable_indicator_osc i j).hasSum fun B ↦ ?_
  have hnn : 0 ≤ t.indicator Φ.osc B := indicator_nonneg (fun _ _ ↦ Φ.osc_nonneg _) _
  by_cases hiB : i ∈ B
  · have hB : B ∈ {B : Finset I | ¬Disjoint B {i}} := by
      simpa [Finset.disjoint_singleton_right] using hiB
    rw [indicator_of_mem hB, indicator_of_mem hB, Real.norm_eq_abs]
    by_cases hjB : j ∈ B
    · rw [indicator_of_mem (show B ∈ t from ⟨hiB, hjB⟩)]
      exact Φ.abs_sub_le_osc B x y
    · rwa [Φ.dependsOn B fun k hk ↦ h k (ne_of_mem_of_not_mem hk hjB), sub_self, abs_zero]
  · have hB : B ∉ {B : Finset I | ¬Disjoint B {i}} := by
      simpa [Finset.disjoint_singleton_right] using hiB
    rwa [indicator_of_notMem hB, indicator_of_notMem hB, sub_zero, norm_zero]

end Finite

/-! ### The single-site Gibbs kernels -/

/-- **The law of the spin at `i` under the single-site Gibbs distribution.** The mass that
`γ_{i}(· | ω)` gives to the spin at `i` lying in `A` is the Boltzmann mass of `A` for the
energies `s ↦ H_{i}(update ω i s)`. -/
theorem toReal_gibbsDistribution_singleton_apply_setOf_mem [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable I] [DecidableEq I] (i : I) (ω : I → S) (A : Set S) :
    (Φ.gibbsDistribution {i} ω {x | x i ∈ A}).toReal =
      (∑ s, A.indicator (fun s ↦ exp (-Φ.hamiltonian {i} (update ω i s))) s) /
        ∑ s, exp (-Φ.hamiltonian {i} (update ω i s)) := by
  let : Unique ({i} : Finset I) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun k ↦ Subtype.ext (Finset.mem_singleton.1 k.property)⟩
  let e := Equiv.funUnique ({i} : Finset I) S
  have hZ : Φ.partitionFunction {i} ω = ∑ s, exp (-Φ.hamiltonian {i} (update ω i s)) := by
    rw [partitionFunction_eq_sum_updateFinset]
    exact Fintype.sum_equiv e _ _ fun ζ ↦ by rw [updateFinset_singleton]; rfl
  rw [gibbsDistribution_apply_eq_sum_updateFinset, ENNReal.toReal_sum, Finset.sum_div]
  · refine Fintype.sum_equiv e _ _ fun ζ ↦ ?_
    rw [updateFinset_singleton]
    change _ = A.indicator _ (ζ ⟨i, _⟩) / _
    by_cases hA : ζ ⟨i, Finset.mem_singleton_self i⟩ ∈ A
    · rw [indicator_of_mem (show update ω i _ ∈ {x : I → S | x i ∈ A} by simpa using hA),
        indicator_of_mem hA, ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le
          (Φ.partitionFunction_pos _ _).le),
        Φ.partitionFunction_congr (η := ω) fun k hk ↦ update_of_ne
          (fun hki ↦ hk (Finset.mem_singleton.2 hki)) _ _, hZ]
    · rw [indicator_of_notMem (show update ω i _ ∉ {x : I → S | x i ∈ A} by simpa using hA),
        indicator_of_notMem hA, ENNReal.toReal_zero, zero_div]
  · intro ζ _
    by_cases hA : updateFinset ω {i} ζ ∈ {x : I → S | x i ∈ A}
    · simp only [indicator_of_mem hA, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]
    · simp only [indicator_of_notMem hA, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]

/-! ### Dobrushin's coefficient of the Gibbs kernels -/

section Kernel

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- **The oscillation bound for Dobrushin's coefficient.** For an absolutely summable potential,
the interdependence coefficient of its Gibbs kernels is at most half the oscillation of the
energies of the sets containing both sites: `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`. -/
theorem dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal ((∑' B : {B : Finset I | i ∈ B ∧ j ∈ B}, Φ.osc B) / 2) := by
  classical
  have := Fintype.ofFinite S
  refine dobrushinCoeff_le fun ω ω' hω A _ ↦ ENNReal.ofReal_le_ofReal ?_
  have hset : {x : (⊤ : Subshift Γ I S) | x.val i ∈ A} = Subtype.val ⁻¹' {x : I → S | x i ∈ A} :=
    rfl
  simp only [hset, gibbsKernel_apply_preimage, toReal_gibbsDistribution_singleton_apply_setOf_mem]
  refine abs_sum_indicator_exp_neg_div_sub_le A (tsum_nonneg fun _ ↦ Φ.osc_nonneg _)
    fun s ↦ abs_hamiltonian_singleton_sub_le hΦ i fun k hk ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp
  · simp [update_of_ne hki, hω k hk]

/-- The single-site Gibbs kernel at `i` does not see the spin at `i`, so `c_{ii} = 0`. -/
@[simp]
theorem dobrushinCoeff_gibbsKernel_self (hΦ : Φ.IsAbsSummable) (i : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i i = 0 := by
  refine le_antisymm (dobrushinCoeff_le fun ω ω' hω A _ ↦ ?_) zero_le
  have hset : {x : (⊤ : Subshift Γ I S) | x.val i ∈ A} = Subtype.val ⁻¹' {x : I → S | x i ∈ A} :=
    rfl
  simp only [hset, gibbsKernel_apply_preimage, Φ.gibbsDistribution_congr (Λ := {i})
    (ω := ω.val) (η := ω'.val) fun k hk ↦ hω k fun hki ↦ hk (Finset.mem_singleton.2 hki),
    sub_self, abs_zero, ENNReal.ofReal_zero, le_refl]

/-- **Dobrushin's row sums for a potential.** For an absolutely summable potential,
`∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`: each set `B ∋ i` contributes its oscillation to the
`|B| - 1` coefficients `c_{ij}` with `j ∈ B`, `j ≠ i`. -/
theorem tsum_dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i : I) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      (∑' B : {B : Finset I | i ∈ B}, ((B.val.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Φ.osc B)) /
        2 := by
  classical
  -- The bound on `c_{ij}`, written as a sum over all finite sets that vanishes for `j = i`.
  have hj (j : I) : dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      (∑' B, {B : Finset I | i ∈ B ∧ j ∈ B.erase i}.indicator
        (fun B ↦ ENNReal.ofReal (Φ.osc B)) B) / 2 := by
    rcases eq_or_ne j i with rfl | hji
    · simp
    have ht : {B : Finset I | i ∈ B ∧ j ∈ B.erase i} = {B : Finset I | i ∈ B ∧ j ∈ B} := by
      ext B
      simp [Finset.mem_erase, hji]
    refine (dobrushinCoeff_gibbsKernel_le Γ hΦ i j).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ Φ.osc_nonneg _) (summable_subtype_iff_indicator.2 (hΦ.summable_indicator_osc i j)),
      ENNReal.ofReal_ofNat, ht]
    exact congrArg (· / 2) (tsum_subtype {B : Finset I | i ∈ B ∧ j ∈ B}
      fun B ↦ ENNReal.ofReal (Φ.osc B))
  refine (tsum_le_tsum hj).trans_eq ?_
  simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine congrArg (· * 2⁻¹) (Eq.trans ?_ (tsum_subtype {B : Finset I | i ∈ B}
    fun B ↦ ((B.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Φ.osc B)).symm)
  refine tsum_congr fun B ↦ ?_
  by_cases hiB : i ∈ B
  · rw [indicator_of_mem (show B ∈ {B : Finset I | i ∈ B} from hiB),
      tsum_eq_sum (s := B.erase i) fun j hj ↦ indicator_of_notMem
        (show B ∉ {B : Finset I | i ∈ B ∧ j ∈ B.erase i} from fun h ↦ hj h.2) _,
      Finset.sum_congr rfl fun j hj ↦ indicator_of_mem (show B ∈ {B : Finset I | i ∈ B ∧
        j ∈ B.erase i} from ⟨hiB, hj⟩) _,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hiB]
  · rw [indicator_of_notMem (show B ∉ {B : Finset I | i ∈ B} from hiB)]
    exact tsum_eq_zero_iff.2 fun j ↦ indicator_of_notMem
      (show B ∉ {B : Finset I | i ∈ B ∧ j ∈ B.erase i} from fun h ↦ hiB h.1) _

end Kernel

section Uniqueness

variable {Φ} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable I] [Nonempty S]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S] [DiscreteTopology S]

/-- **Dobrushin's uniqueness criterion for a potential.** An absolutely summable potential with
`sup_i ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 1` has exactly one Gibbs probability measure. -/
theorem existsUnique_isGibbs_gibbsSpecification_of_osc (hΦ : Φ.IsAbsSummable)
    (hc : (⨆ i, (∑' B : {B : Finset I | i ∈ B},
      ((B.val.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Φ.osc B)) / 2) < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΦ).IsGibbs μ := by
  refine Specification.existsUnique_isGibbs_of_dobrushin _
    (isQuasilocal_gibbsSpecification Γ hΦ) ?_
  simp only [gibbsSpecification_kernel]
  exact (iSup_mono fun i ↦ tsum_dobrushinCoeff_gibbsKernel_le Γ hΦ i).trans_lt hc

end Uniqueness

end Potential

end TauCeti
