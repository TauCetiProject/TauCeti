/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Arrays.Basic
import TauCeti.Logic.Function.DependsOn
import TauCeti.MeasureTheory.Integral.Prod.Ext
import TauCeti.Probability.Moments.CompactDeterminacy
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# The Ghirlanda–Guerra identities for the law of an array

Let `ρ` be a probability measure, the law of a random array `R = (R (i, j))`. In the theory of spin
glasses `R (i, j)` is the overlap of the replicas `i` and `j`. The Ghirlanda–Guerra identities
describe the joint law of the entry `R (0, n)` of a new replica and the entries `R (i, j)`, `i ≠ j`,
of the first `n` replicas: it is the mixture, with weights `1 / n`, of the law in which the new
entry is an independent copy of `R (0, 1)` and of the `n - 1` laws in which it is equal to
`R (0, l)`, `l = 1, …, n - 1`. For symmetric positive semidefinite arrays they are the hypothesis of
Panchenko's ultrametricity theorem. The definition is stated for every measure `ρ`.

Diagonal entries are left out: the identities say nothing about functions of `R (i, i)`. Replicas
are numbered from `0`, and the entries may lie in any measurable space.

## Main definitions

* `TauCeti.Probability.GhirlandaGuerra`: the identities, tested on products `f R * ψ (R (0, n))` of
  bounded measurable functions, where `f` depends only on the old entries.

## Main results

* `TauCeti.Probability.ghirlandaGuerra_iff_map_eq`: the identities as equalities of joint laws;
* `TauCeti.Probability.ghirlandaGuerra_iff_forall_boundedContinuousFunction`: for a finite measure,
  and entries in a space with its Borel σ-algebra in which closed sets can be approximated by
  bounded continuous functions, it is enough to test products of bounded continuous functions of one
  entry;
* `TauCeti.Probability.ghirlandaGuerra_iff_forall_integral_monomial`: for the law of a real array
  with almost surely bounded entries off the diagonal, it is enough to test monomials;
* `TauCeti.Probability.ghirlandaGuerra_of_tendsto` and
  `TauCeti.Probability.isClosed_setOf_ghirlandaGuerra`: for finite measures, and entries in a second
  countable space of the same kind, the identities pass to weak limits of the laws of finite blocks;
* `TauCeti.Probability.GhirlandaGuerra.integral_eq`: the identities for a bounded function of the
  old entries and the new entry together, with values in a normed space;
* `TauCeti.Probability.GhirlandaGuerra.map_eq_of_jointlyExchangeable` and
  `TauCeti.Probability.GhirlandaGuerra.integral_mul_eq_of_jointlyExchangeable`: for a jointly
  exchangeable array, replica `0` can be replaced by any replica `k < n`;
* `TauCeti.Probability.GhirlandaGuerra.map`: the identities pass to the array `κ (R (i, j))`;
* `TauCeti.Probability.GhirlandaGuerra.integral_sq_eq_sq_integral`: if `R (0, 1) = R (0, 2)` almost
  surely, then `E[ψ(R (0, 1))²] = E[ψ(R (0, 1))]²` for every bounded measurable `ψ`;
* `TauCeti.Probability.ghirlandaGuerra_of_ae_eq_const`: an array whose entries `R (0, l)`, `l ≠ 0`,
  are all equal to one constant satisfies them.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 2.4, (2.106).
* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  f5adb9c714b7b0527d02aa8de8c77786ab12a332, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Exchangeable/GhirlandaGuerra/Identities.lean`
  (`ProbabilityTheory.GhirlandaGuerra`, `ProbabilityTheory.ghirlandaGuerra_iff_integral_mul`,
  `ProbabilityTheory.GhirlandaGuerra.integral_eq`, `ProbabilityTheory.GhirlandaGuerra.map`,
  `ProbabilityTheory.ghirlandaGuerra_of_zero`). The criterion for monomials and the passage to weak
  limits are adapted from `MomentCriterion.lean` in the same folder, at commit
  869f34fdd2713962e7637d26d600b337f69ee900
  (`ProbabilityTheory.ghirlandaGuerra_of_integral_prod_pow_mul_pow`,
  `ProbabilityTheory.ghirlandaGuerra_pi_of_tendsto`), with other proofs.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E] {ρ : Measure (ℕ × ℕ → E)}

/-- **The Ghirlanda–Guerra identities** for the law `ρ` of an array: for every `n ≥ 1`, every
bounded measurable `f` that depends only on the entries off the diagonal with both indices below
`n`, and every bounded measurable `ψ`,
`E[f ψ(R (0, n))] = (1/n) E[f] E[ψ(R (0, 1))] + (1/n) ∑_{1 ≤ l < n} E[f ψ(R (0, l))]`. -/
def GhirlandaGuerra (ρ : Measure (ℕ × ℕ → E)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : (ℕ × ℕ → E) → ℝ, Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
    DependsOn f ((range n).offDiag : Set (ℕ × ℕ)) →
      ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
        ∫ r, f r * ψ (r (0, n)) ∂ρ =
          1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
            1 / n * ∑ l ∈ Ico 1 n, ∫ r, f r * ψ (r (0, l)) ∂ρ

/-- The defining identities. This is the simp normal form of the predicate, and serves as both its
introduction and its elimination rule. -/
@[simp]
theorem ghirlandaGuerra_def : GhirlandaGuerra ρ ↔
    ∀ n : ℕ, 1 ≤ n → ∀ f : (ℕ × ℕ → E) → ℝ, Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
      DependsOn f ((range n).offDiag : Set (ℕ × ℕ)) →
        ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
          ∫ r, f r * ψ (r (0, n)) ∂ρ =
            1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
              1 / n * ∑ l ∈ Ico 1 n, ∫ r, f r * ψ (r (0, l)) ∂ρ :=
  (Iff.rfl)

/-! ## Joint laws and test functions -/

section JointLaw

variable {S : Finset (ℕ × ℕ)} {s : Finset ℕ} {k : ℕ}

/-- The left side of the Ghirlanda–Guerra identities for joint laws is a finite measure. -/
private instance [IsFiniteMeasure ρ] {n l : ℕ} :
    IsFiniteMeasure ((n : ℝ≥0∞) • ρ.map fun r ↦ (S.restrict r, r (k, l))) :=
  Measure.smul_finite _ (ENNReal.natCast_ne_top n)

/-- The integral of a function under the joint law of the entries in `S` and the entry
`R (k, l)`. -/
private theorem integral_map_restrict_prodMk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (S → E) × E → F} (hg : StronglyMeasurable g) (l : ℕ) :
    ∫ x, g x ∂ρ.map (fun r ↦ (S.restrict r, r (k, l))) = ∫ r, g (S.restrict r, r (k, l)) ∂ρ :=
  integral_map (by fun_prop) hg.aestronglyMeasurable

/-- The integral of a function under the right side of the Ghirlanda–Guerra identities for joint
laws. -/
private theorem integral_map_prod_map_add_sum [SFinite ρ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (S → E) × E → F} (hg : StronglyMeasurable g)
    (hi : Integrable g ((ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
      ∑ l ∈ s, ρ.map fun r ↦ (S.restrict r, r (k, l)))) :
    ∫ x, g x ∂((ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
        ∑ l ∈ s, ρ.map fun r ↦ (S.restrict r, r (k, l))) =
      (∫ r, ∫ r', g (S.restrict r, r' (0, 1)) ∂ρ ∂ρ) +
        ∑ l ∈ s, ∫ r, g (S.restrict r, r (k, l)) ∂ρ := by
  have hfst : AEMeasurable (fun r : ℕ × ℕ → E ↦ r (0, 1)) ρ :=
    (measurable_pi_apply _).aemeasurable
  have hprod : ∫ x, g x ∂(ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1)) =
      ∫ r, ∫ r', g (S.restrict r, r' (0, 1)) ∂ρ ∂ρ := calc
    _ = ∫ a, ∫ b, g (a, b) ∂ρ.map (fun r ↦ r (0, 1)) ∂ρ.map S.restrict :=
      integral_prod _ hi.left_of_add_measure
    _ = ∫ r, ∫ b, g (S.restrict r, b) ∂ρ.map (fun r ↦ r (0, 1)) ∂ρ :=
      integral_map (by fun_prop) hg.integral_prod_right'.aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun r ↦ integral_map hfst
      (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable)
  calc
    _ = (∫ x, g x ∂(ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1))) +
        ∫ x, g x ∂∑ l ∈ s, ρ.map fun r ↦ (S.restrict r, r (k, l)) :=
      integral_add_measure hi.left_of_add_measure hi.right_of_add_measure
    _ = _ := congrArg₂ _ hprod <| (integral_finsetSum_measure fun l hl ↦
      integrable_finsetSum_measure.1 hi.right_of_add_measure l hl).trans
        (sum_congr rfl fun l _ ↦ integral_map_restrict_prodMk hg l)

/-- One Ghirlanda–Guerra identity, for the row `k` of the array and one pair of test functions,
says that the product of the two functions has the same integral under two joint laws. -/
private theorem integral_mul_eq_iff [SFinite ρ] {n : ℕ} (hn : 1 ≤ n) {f : (S → E) → ℝ}
    {ψ : E → ℝ} (hf : Measurable f) (hψ : Measurable ψ)
    (hi : Integrable (fun x ↦ f x.1 * ψ x.2) ((ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
      ∑ l ∈ s, ρ.map fun r ↦ (S.restrict r, r (k, l)))) :
    ∫ x, f x.1 * ψ x.2 ∂((n : ℝ≥0∞) • ρ.map fun r ↦ (S.restrict r, r (k, n))) =
        ∫ x, f x.1 * ψ x.2 ∂((ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ s, ρ.map fun r ↦ (S.restrict r, r (k, l))) ↔
      ∫ r, f (S.restrict r) * ψ (r (k, n)) ∂ρ =
        1 / n * ((∫ r, f (S.restrict r) ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
          1 / n * ∑ l ∈ s, ∫ r, f (S.restrict r) * ψ (r (k, l)) ∂ρ := by
  have hg : StronglyMeasurable fun x : (S → E) × E ↦ f x.1 * ψ x.2 := by fun_prop
  have hleft : ∫ x, f x.1 * ψ x.2 ∂((n : ℝ≥0∞) • ρ.map fun r ↦ (S.restrict r, r (k, n))) =
      n * ∫ r, f (S.restrict r) * ψ (r (k, n)) ∂ρ := by
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul, integral_map_restrict_prodMk hg]
  rw [hleft, integral_map_prod_map_add_sum hg hi, ← mul_add, one_div]
  simp only [integral_const_mul, integral_mul_const]
  exact (eq_inv_mul_iff_mul_eq₀ (by positivity)).symm

/-- `integral_mul_eq_iff` for bounded test functions. -/
private theorem integral_mul_eq_iff_of_bounded [IsFiniteMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    {f : (S → E) → ℝ} {ψ : E → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hψ : Measurable ψ) (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ x, f x.1 * ψ x.2 ∂((n : ℝ≥0∞) • ρ.map fun r ↦ (S.restrict r, r (k, n))) =
        ∫ x, f x.1 * ψ x.2 ∂((ρ.map S.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ s, ρ.map fun r ↦ (S.restrict r, r (k, l))) ↔
      ∫ r, f (S.restrict r) * ψ (r (k, n)) ∂ρ =
        1 / n * ((∫ r, f (S.restrict r) ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
          1 / n * ∑ l ∈ s, ∫ r, f (S.restrict r) * ψ (r (k, l)) ∂ρ := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hψb
  simp only [← Real.norm_eq_abs] at hC hD
  exact integral_mul_eq_iff hn hf hψ <| .bdd_mul (c := C)
    (.of_bound (hψ.comp measurable_snd).aestronglyMeasurable D (ae_of_all _ fun x ↦ hD x.2))
    (hf.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun x ↦ hC x.1)

/-- One Ghirlanda–Guerra identity, for the row `k` of the array, as an equality of joint laws. -/
private theorem map_restrict_eq_iff [IsFiniteMeasure ρ] {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ≥0∞) • ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (k, n))) =
        (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ s, ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (k, l))) ↔
      ∀ f : (ℕ × ℕ → E) → ℝ, Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
        DependsOn f ((range n).offDiag : Set (ℕ × ℕ)) →
          ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
            ∫ r, f r * ψ (r (k, n)) ∂ρ =
              1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
                1 / n * ∑ l ∈ s, ∫ r, f r * ψ (r (k, l)) ∂ρ := by
  constructor
  · intro h f hf hfb hfd ψ hψ hψb
    cases isEmpty_or_nonempty E
    · simp [Measure.eq_zero_of_isEmpty ρ]
    -- `f` is a function of the old entries: fill in the other entries arbitrarily.
    let r₀ : ℕ × ℕ → E := fun _ ↦ Classical.arbitrary E
    let g : ((range n).offDiag → E) → ℝ := fun x ↦ f (Function.updateFinset r₀ _ x)
    have hg : Measurable g := hf.comp measurable_updateFinset
    have hgf (r : ℕ × ℕ → E) : g ((range n).offDiag.restrict r) = f r :=
      hfd.apply_updateFinset_restrict r₀ r
    have key := (integral_mul_eq_iff_of_bounded (k := k) hn hg (hfb.imp fun C hC x ↦ hC _) hψ
      hψb).1 (by rw [h])
    simpa only [hgf] using key
  · intro h
    exact Measure.ext_of_integral_mul fun f ψ hf hfb hψ hψb ↦
      (integral_mul_eq_iff_of_bounded hn hf hfb hψ hψb).2 <|
        h (fun r ↦ f ((range n).offDiag.restrict r)) (by fun_prop) (hfb.imp fun C hC r ↦ hC _)
          (fun r r' hr ↦ congrArg f (dependsOn_restrict _ hr)) ψ hψ hψb

end JointLaw

/-! ## Equivalent forms -/

/-- **The Ghirlanda–Guerra identities as equalities of joint laws.** For every `n ≥ 1`, `n` times
the joint law of the old entries `(R (i, j))`, `i ≠ j`, `i, j < n`, and the new entry `R (0, n)` is
the product of the laws of the old entries and of `R (0, 1)`, plus the joint laws of the old entries
and `R (0, l)` for `1 ≤ l < n`. -/
theorem ghirlandaGuerra_iff_map_eq [IsFiniteMeasure ρ] :
    GhirlandaGuerra ρ ↔ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ≥0∞) • ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (0, n))) =
        (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ Ico 1 n, ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, l)) :=
  forall₂_congr fun _ hn ↦ (map_restrict_eq_iff hn).symm

/-- **Products of bounded continuous functions suffice** in the Ghirlanda–Guerra identities: it is
enough to test them on `f R = ∏ f_p(R p)`, the product over the pairs `p` of distinct old replicas,
and `ψ`, for bounded continuous functions `f_p` and `ψ` of one entry. Here `ρ` is a finite measure,
and the entries lie in a space with its Borel σ-algebra in which the indicator of every closed set
is a limit of bounded continuous functions (`HasOuterApproxClosed`), such as a metric space. -/
theorem ghirlandaGuerra_iff_forall_boundedContinuousFunction [TopologicalSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] [IsFiniteMeasure ρ] :
    GhirlandaGuerra ρ ↔ ∀ n : ℕ, 1 ≤ n → ∀ (f : ℕ × ℕ → E →ᵇ ℝ) (ψ : E →ᵇ ℝ),
      ∫ r, (∏ p ∈ (range n).offDiag, f p (r p)) * ψ (r (0, n)) ∂ρ =
        1 / n * ((∫ r, ∏ p ∈ (range n).offDiag, f p (r p) ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
          1 / n * ∑ l ∈ Ico 1 n,
            ∫ r, (∏ p ∈ (range n).offDiag, f p (r p)) * ψ (r (0, l)) ∂ρ := by
  have hb {ι : Type} (t : Finset ι) (f : ι → E →ᵇ ℝ) (x : ι → E) :
      |∏ p ∈ t, f p (x p)| ≤ ∏ p ∈ t, ‖f p‖ := by
    rw [abs_prod]
    refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ ?_
    simpa only [Real.norm_eq_abs] using (f p).norm_coe_le_norm (x p)
  refine ⟨fun h n hn f ψ ↦ ?_, fun h ↦ ghirlandaGuerra_iff_map_eq.2 fun n hn ↦ ?_⟩
  · have hf : Measurable fun r : ℕ × ℕ → E ↦ ∏ p ∈ (range n).offDiag, f p (r p) := by
      fun_prop
    exact h n hn _ hf ⟨_, hb (range n).offDiag f⟩
      (fun r r' hr ↦ prod_congr rfl fun p hp ↦ congrArg (f p) (hr p hp)) ψ
      ψ.continuous.measurable ⟨_, ψ.norm_coe_le_norm⟩
  · refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f ψ ↦ ?_
    have hf : Measurable fun x : (range n).offDiag → E ↦ ∏ p, f p (x p) := by
      fun_prop
    refine (integral_mul_eq_iff_of_bounded hn hf ⟨_, hb univ f⟩ ψ.continuous.measurable
      ⟨_, ψ.norm_coe_le_norm⟩).2 ?_
    -- Extend the family `f` to all pairs by `1`.
    have hprod (r : ℕ × ℕ → E) : ∏ p ∈ (range n).offDiag, Function.extend Subtype.val f 1 p (r p) =
        ∏ p, f p ((range n).offDiag.restrict r p) := by
      rw [← prod_coe_sort]
      simp only [Subtype.val_injective.extend_apply, Finset.restrict_def]
    simpa only [hprod] using h n hn (Function.extend Subtype.val f 1) ψ

/-- If every entry off the diagonal is almost surely bounded, then the joint laws in the
Ghirlanda–Guerra identities are carried by one compact set. -/
private theorem exists_isCompact_ae_mem {ρ : Measure (ℕ × ℕ → ℝ)}
    (hρ : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → ∃ C, ∀ᵐ r ∂ρ, |r p| ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : Set (((range n).offDiag → ℝ) × ℝ), IsCompact K ∧
      (∀ᵐ x ∂ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, n)), x ∈ K) ∧
        ∀ᵐ x ∂(ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ Ico 1 n, ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, l)), x ∈ K := by
  choose! C hC using hρ
  obtain ⟨D, hD⟩ := ((Icc 1 n).image fun l ↦ C (0, l)).exists_le
  let A : Set ((range n).offDiag → ℝ) := Set.univ.pi fun p ↦ Set.Icc (-C p) (C p)
  have hA : IsCompact A := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK : IsCompact (A ×ˢ Set.Icc (-D) D) := hA.prod isCompact_Icc
  have hold : ∀ᵐ r ∂ρ, ((range n).offDiag.restrict r : (range n).offDiag → ℝ) ∈ A :=
    (ae_all_iff.2 fun p : (range n).offDiag ↦ hC p (mem_offDiag.1 p.property).2.2).mono
      fun r hr p _ ↦ abs_le.1 (hr p)
  have hnew {l : ℕ} (hl : l ∈ Icc 1 n) : ∀ᵐ r ∂ρ, r (0, l) ∈ Set.Icc (-D) D :=
    (hC (0, l) (by grind)).mono fun r hr ↦ abs_le.1 (hr.trans (hD _ (mem_image_of_mem _ hl)))
  have hjoint {l : ℕ} (hl : l ∈ Icc 1 n) :
      ∀ᵐ x ∂ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, l)), x ∈ A ×ˢ Set.Icc (-D) D :=
    (ae_map_iff (by fun_prop) hK.measurableSet).2 (hold.and (hnew hl))
  refine ⟨_, hK, hjoint (right_mem_Icc.2 hn), ae_add_measure_iff.2
    ⟨?_, ae_finsetSum_measure_iff.2 fun l hl ↦ hjoint (Ico_subset_Icc_self hl)⟩⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae <|
      (ae_map_iff (by fun_prop) hA.measurableSet).2 hold,
    Measure.quasiMeasurePreserving_snd.ae <|
      (ae_map_iff (measurable_pi_apply _).aemeasurable measurableSet_Icc).2
        (hnew (left_mem_Icc.2 hn))] with x hx hy using Set.mk_mem_prod hx hy

/-- **Monomials suffice** in the Ghirlanda–Guerra identities for real arrays: if every entry off the
diagonal is almost surely bounded, it is enough to test them on monomials in the entries `R (i, j)`,
`i ≠ j`, of the old replicas and on `ψ x = x ^ k` with `k ≥ 1`.

The entries must be bounded: if all of them are equal to one Cauchy variable, both sides of the
identities for monomials are `0`, since the integrals do not converge, but the Ghirlanda–Guerra
identities fail. The total mass must be `0` or `1`: twice the Dirac mass at the zero array satisfies
the identities for monomials with `k ≥ 1`, but not the identity for `f = 1` and `ψ = 1`. -/
theorem ghirlandaGuerra_iff_forall_integral_monomial {ρ : Measure (ℕ × ℕ → ℝ)}
    [IsZeroOrProbabilityMeasure ρ] (hρ : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → ∃ C, ∀ᵐ r ∂ρ, |r p| ≤ C) :
    GhirlandaGuerra ρ ↔ ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ × ℕ → ℕ) (k : ℕ), 1 ≤ k →
      ∫ r, (∏ p ∈ (range n).offDiag, r p ^ m p) * r (0, n) ^ k ∂ρ =
        1 / n * ((∫ r, ∏ p ∈ (range n).offDiag, r p ^ m p ∂ρ) * ∫ r, r (0, 1) ^ k ∂ρ) +
          1 / n * ∑ l ∈ Ico 1 n,
            ∫ r, (∏ p ∈ (range n).offDiag, r p ^ m p) * r (0, l) ^ k ∂ρ := by
  rw [ghirlandaGuerra_iff_map_eq]
  refine forall₂_congr fun n hn ↦ ?_
  obtain ⟨K, hK, hleft, hright⟩ := exists_isCompact_ae_mem hρ hn
  have hiff (m : (range n).offDiag → ℕ) (k : ℕ) := by
    have hi := (Continuous.continuousOn (f := fun x : ((range n).offDiag → ℝ) × ℝ ↦
      (∏ p, x.1 p ^ m p) * x.2 ^ k) (by fun_prop)).integrableOn_compact (μ :=
        (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ Ico 1 n, ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, l))) hK
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hright] at hi
    exact integral_mul_eq_iff (k := 0) hn (f := fun x ↦ ∏ p, x p ^ m p) (ψ := (· ^ k))
      (by fun_prop) (by fun_prop) hi
  have hprod (m : ℕ × ℕ → ℕ) (r : ℕ × ℕ → ℝ) : ∏ p ∈ (range n).offDiag, r p ^ m p =
      ∏ p, (range n).offDiag.restrict r p ^ m p := (prod_coe_sort _ fun p ↦ r p ^ m p).symm
  refine ⟨fun h m k _ ↦ ?_, fun h ↦ ?_⟩
  · have key := (hiff (fun p ↦ m p) k).1 (by rw [h])
    simpa only [hprod] using key
  · refine Measure.ext_of_forall_integral_monomial_mul_pow_eq_of_support hK
      (ae_iff.mp (Measure.ae_smul_measure hleft _)) (ae_iff.mp hright) fun m k ↦ (hiff m k).2 ?_
    rcases k.eq_zero_or_pos with rfl | hk
    · -- The identity for `ψ = 1` holds because the total mass is `0` or `1`.
      rcases eq_zero_or_isProbabilityMeasure ρ with rfl | _
      · simp
      · simp only [pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, sum_const,
          Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
        field
    · -- Extend the family of exponents to all pairs.
      simpa only [hprod, Subtype.val_injective.extend_apply] using
        h (Function.extend Subtype.val m 0) k hk

/-! ## Weak limits -/

section Limit

variable [TopologicalSpace E] [SecondCountableTopology E] [BorelSpace E] [HasOuterApproxClosed E]

/-- **The Ghirlanda–Guerra identities pass to weak limits of finite blocks.** Let `P i` and `Q` be
finite measures on arrays with entries in a second countable space with its Borel σ-algebra, in
which closed sets can be approximated by bounded continuous functions (`HasOuterApproxClosed`). If
the laws of the entries `R (i, j)`, `i ≠ j`, `i, j < n`, under `P i` converge weakly to their law
under `Q` for every `n`, and `P i` satisfies the identities frequently along the filter, then `Q`
satisfies them. -/
theorem ghirlandaGuerra_of_tendsto {ι : Type*} {u : Filter ι} {P : ι → FiniteMeasure (ℕ × ℕ → E)}
    {Q : FiniteMeasure (ℕ × ℕ → E)}
    (hlim : ∀ n, Tendsto (fun i ↦ (P i).map (range n).offDiag.restrict) u
      (𝓝 (Q.map (range n).offDiag.restrict)))
    (hP : ∃ᶠ i in u, GhirlandaGuerra (P i : Measure (ℕ × ℕ → E))) :
    GhirlandaGuerra (Q : Measure (ℕ × ℕ → E)) := by
  refine ghirlandaGuerra_iff_forall_boundedContinuousFunction.2 fun n hn f ψ ↦ ?_
  have hint (g : ((range (n + 1)).offDiag → E) →ᵇ ℝ) :
      Tendsto (fun i ↦ ∫ r, g ((range (n + 1)).offDiag.restrict r) ∂(P i : Measure (ℕ × ℕ → E))) u
        (𝓝 (∫ r, g ((range (n + 1)).offDiag.restrict r) ∂(Q : Measure (ℕ × ℕ → E)))) := by
    have hmap (R : FiniteMeasure (ℕ × ℕ → E)) :
        ∫ x, g x ∂(R.map (range (n + 1)).offDiag.restrict : Measure _) =
          ∫ r, g ((range (n + 1)).offDiag.restrict r) ∂(R : Measure (ℕ × ℕ → E)) := by
      rw [FiniteMeasure.toMeasure_map]
      exact integral_map (by fun_prop) g.continuous.measurable.aestronglyMeasurable
    simpa only [hmap] using FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (hlim (n + 1)) g
  -- The test functions, as bounded continuous functions of the entries of `n + 1` replicas.
  have hsub : (range n).offDiag ⊆ (range (n + 1)).offDiag :=
    offDiag_mono (range_subset_range.2 n.le_succ)
  let F : ((range (n + 1)).offDiag → E) →ᵇ ℝ := ∏ p : (range n).offDiag,
    (f p).compContinuous ⟨fun x ↦ x ⟨p, hsub p.property⟩, continuous_apply _⟩
  have hF (r : ℕ × ℕ → E) : F ((range (n + 1)).offDiag.restrict r) =
      ∏ p ∈ (range n).offDiag, f p (r p) := by
    simp [F, ← prod_coe_sort (range n).offDiag]
  have hnew {l : ℕ} (hl : l ∈ Icc 1 n) : (0, l) ∈ (range (n + 1)).offDiag := by grind
  let G (l : ℕ) (hl : l ∈ Icc 1 n) : ((range (n + 1)).offDiag → E) →ᵇ ℝ :=
    ψ.compContinuous ⟨fun x ↦ x ⟨(0, l), hnew hl⟩, continuous_apply _⟩
  have hmul {l : ℕ} (hl : l ∈ Icc 1 n) := by simpa [hF, G] using hint (F * G l hl)
  have hone := by simpa [G] using hint (G 1 (left_mem_Icc.2 hn))
  have hold := by simpa only [hF] using hint F
  exact tendsto_nhds_unique_of_frequently_eq (hmul (right_mem_Icc.2 hn))
    (((hold.mul hone).const_mul _).add <| (tendsto_finsetSum _ fun l hl ↦
      hmul (Ico_subset_Icc_self hl)).const_mul _)
    (hP.mono fun i hi ↦ ghirlandaGuerra_iff_forall_boundedContinuousFunction.1 hi n hn f ψ)

/-- The finite measures on arrays that satisfy the Ghirlanda–Guerra identities form a closed set for
weak convergence, if the entries lie in a space as in `ghirlandaGuerra_of_tendsto`. -/
theorem isClosed_setOf_ghirlandaGuerra :
    IsClosed {ρ : FiniteMeasure (ℕ × ℕ → E) | GhirlandaGuerra (ρ : Measure (ℕ × ℕ → E))} :=
  isClosed_iff_frequently.2 fun _ h ↦ ghirlandaGuerra_of_tendsto (fun _ ↦
    FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ tendsto_id (continuous_restrict _)) h

end Limit

namespace GhirlandaGuerra

/-- An infinite measure satisfying the Ghirlanda–Guerra identities gives integral `0` to every
bounded function of finitely many entries off the diagonal. -/
private theorem integral_eq_zero (h : GhirlandaGuerra ρ) (hρ : ¬IsFiniteMeasure ρ) {n : ℕ}
    (hn : 1 ≤ n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ℕ × ℕ → E) → F}
    (hG : StronglyMeasurable G) {C : ℝ} (hC : ∀ r, ‖G r‖ ≤ C)
    (hGd : DependsOn G ((range n).offDiag : Set (ℕ × ℕ))) : ∫ r, G r ∂ρ = 0 := by
  have hone : ∫ _, (1 : ℝ) ∂ρ = 0 := by
    rw [integral_const, measureReal_def, not_isFiniteMeasure_iff.1 hρ, ENNReal.toReal_top,
      zero_smul]
  -- The identity for `‖G‖` and `ψ = 1`.
  have key := h n hn (fun r ↦ ‖G r‖) hG.norm.measurable ⟨C, fun r ↦ by rw [abs_norm]; exact hC r⟩
    (fun r r' hr ↦ congrArg norm (hGd hr)) (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ abs_one.le⟩
  simp only [mul_one, hone, mul_zero, sum_const, Nat.card_Ico, nsmul_eq_mul, zero_add,
    Nat.cast_sub hn, Nat.cast_one] at key
  have hnorm : ∫ r, ‖G r‖ ∂ρ = 0 := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp at key
    linarith
  exact norm_le_zero_iff.1 ((norm_integral_le_integral_norm G).trans_eq hnorm)

/-- The Ghirlanda–Guerra identities for a bounded function, with values in a normed space, of the
old entries and the new entry together. -/
theorem integral_eq (h : GhirlandaGuerra ρ) {n : ℕ} (hn : 1 ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ((range n).offDiag → E) × E → F}
    (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (n : ℝ) • ∫ r, g ((range n).offDiag.restrict r, r (0, n)) ∂ρ =
      (∫ r, ∫ r', g ((range n).offDiag.restrict r, r' (0, 1)) ∂ρ ∂ρ) +
        ∑ l ∈ Ico 1 n, ∫ r, g ((range n).offDiag.restrict r, r (0, l)) ∂ρ := by
  by_cases hρ : IsFiniteMeasure ρ
  · calc
      _ = ∫ x, g x ∂((n : ℝ≥0∞) • ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, n))) := by
        rw [integral_smul_measure, ENNReal.toReal_natCast, integral_map_restrict_prodMk hg]
      _ = _ := by
        rw [ghirlandaGuerra_iff_map_eq.1 h n hn, integral_map_prod_map_add_sum hg <|
          .of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)]
  · -- All the integrals are those of bounded functions of finitely many entries off the diagonal.
    have hzero {l : ℕ} (hl : l ∈ Icc 1 n) :
        ∫ r, g ((range n).offDiag.restrict r, r (0, l)) ∂ρ = 0 := by
      refine h.integral_eq_zero hρ (n := n + 1) (by omega) (hg.comp_measurable (by fun_prop))
        (fun r ↦ hC _) fun r r' hr ↦ congrArg g (Prod.ext (funext fun p ↦ hr _ ?_) (hr _ ?_))
      · have := p.property
        simp only [mem_offDiag, mem_range, coe_offDiag, Set.mem_offDiag, mem_coe] at this ⊢
        omega
      · simp only [mem_Icc, mem_offDiag, mem_range, mem_coe] at hl ⊢
        omega
    have hinner (r : ℕ × ℕ → E) :
        ∫ r', g ((range n).offDiag.restrict r, r' (0, 1)) ∂ρ = 0 :=
      h.integral_eq_zero hρ one_le_two (hg.comp_measurable (by fun_prop)) (fun r' ↦ hC _)
        fun r' r'' hr ↦ congrArg (fun x ↦ g (_, x)) (hr (0, 1) (by simp))
    rw [hzero (right_mem_Icc.2 hn), smul_zero,
      sum_eq_zero fun l hl ↦ hzero (Ico_subset_Icc_self hl)]
    simp only [hinner, integral_zero, add_zero]

/-! ## Any replica in place of the first -/

/-- **Any replica can play the role of the first**: for a jointly exchangeable array, the
Ghirlanda–Guerra identities hold with any row `k < n` in place of the row `0`, the sum being over
the old replicas `l ≠ k`. -/
theorem integral_mul_eq_of_jointlyExchangeable (h : GhirlandaGuerra ρ)
    (hρ : JointlyExchangeable ρ fun p r ↦ r p) {n k : ℕ} (hk : k < n) {f : (ℕ × ℕ → E) → ℝ}
    (hf : Measurable f) (hfb : ∃ C, ∀ r, |f r| ≤ C)
    (hfd : DependsOn f ((range n).offDiag : Set (ℕ × ℕ))) {ψ : E → ℝ} (hψ : Measurable ψ)
    (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ r, f r * ψ (r (k, n)) ∂ρ =
      1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
        1 / n * ∑ l ∈ (range n).erase k, ∫ r, f r * ψ (r (k, l)) ∂ρ := by
  have hn : 0 < n := k.zero_le.trans_lt hk
  -- The transposition of `0` and `k` preserves the law and the set of old replicas.
  let σ := Equiv.swap 0 k
  have hσk : σ k = 0 := Equiv.swap_apply_right 0 k
  have hσσ (i : ℕ) : σ (σ i) = i := Equiv.swap_apply_self 0 k i
  have hσn : σ n = n := Equiv.swap_apply_of_ne_of_ne hn.ne' hk.ne'
  have hσ (i : ℕ) : σ i < n ↔ i < n := by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hint {G : (ℕ × ℕ → E) → ℝ} (hG : Measurable G) :
      ∫ r, G r ∂ρ = ∫ r, G (fun p ↦ r (σ p.1, σ p.2)) ∂ρ := by
    conv_lhs => rw [← hρ.map_pairReindex σ]
    rw [integral_map (measurable_pairReindex σ σ).aemeasurable hG.aestronglyMeasurable]
    simp only [pairReindex_def]
  obtain ⟨C, hC⟩ := hfb
  have key := h n hn (fun r ↦ f fun p ↦ r (σ p.1, σ p.2)) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
    (fun r r' hr ↦ hfd fun p hp ↦ hr _ (by simpa [hσ] using hp)) ψ hψ hψb
  rw [hint (G := fun r ↦ f r * ψ (r (k, n))) (by fun_prop), hint hf]
  simp only [hσk, hσn]
  rw [key]
  congr 2
  refine sum_nbij' σ σ (fun l hl ↦ ?_) (fun l hl ↦ ?_) (fun l _ ↦ hσσ l) (fun l _ ↦ hσσ l)
    fun l _ ↦ ?_
  · rw [mem_Ico] at hl
    refine mem_erase.2 ⟨fun h ↦ ?_, mem_range.2 ((hσ l).2 hl.2)⟩
    have := hσσ l
    rw [h, hσk] at this
    omega
  · rw [mem_erase, mem_range] at hl
    refine mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 fun h ↦ hl.1 (σ.injective (h.trans hσk.symm)), ?_⟩
    exact (hσ l).2 hl.2
  · rw [hint (G := fun r ↦ f r * ψ (r (k, σ l))) (by fun_prop)]
    simp only [hσk, hσσ]

/-- **Any replica can play the role of the first**, as an equality of joint laws. This is
`GhirlandaGuerra.integral_mul_eq_of_jointlyExchangeable` for all test functions together. -/
theorem map_eq_of_jointlyExchangeable [IsFiniteMeasure ρ] (h : GhirlandaGuerra ρ)
    (hρ : JointlyExchangeable ρ fun p r ↦ r p) {n k : ℕ} (hk : k < n) :
    (n : ℝ≥0∞) • ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (k, n))) =
      (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
        ∑ l ∈ (range n).erase k, ρ.map fun r ↦ ((range n).offDiag.restrict r, r (k, l)) :=
  (map_restrict_eq_iff (k.zero_le.trans_lt hk)).2 fun _ hf hfb hfd _ hψ hψb ↦
    h.integral_mul_eq_of_jointlyExchangeable hρ hk hf hfb hfd hψ hψb

/-! ## Images and examples -/

/-- The Ghirlanda–Guerra identities pass from the array `R (i, j)` to the array `κ (R (i, j))`. -/
protected theorem map {E' : Type*} [MeasurableSpace E'] (h : GhirlandaGuerra ρ) {κ : E → E'}
    (hκ : Measurable κ) : GhirlandaGuerra (ρ.map fun r p ↦ κ (r p)) := by
  rintro n hn f hf ⟨C, hC⟩ hfd ψ hψ ⟨D, hD⟩
  have hm : Measurable fun (r : ℕ × ℕ → E) p ↦ κ (r p) := by fun_prop
  have := h n hn (fun r ↦ f fun p ↦ κ (r p)) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
    (fun r r' hr ↦ hfd fun p hp ↦ congrArg κ (hr p hp)) (fun x ↦ ψ (κ x)) (by fun_prop)
    ⟨D, fun _ ↦ hD _⟩
  have hi {G : (ℕ × ℕ → E') → ℝ} (hG : Measurable G) :
      ∫ r, G r ∂ρ.map (fun r p ↦ κ (r p)) = ∫ r, G (fun p ↦ κ (r p)) ∂ρ :=
    integral_map hm.aemeasurable hG.aestronglyMeasurable
  rw [hi (G := fun r ↦ f r * ψ (r (0, n))) (by fun_prop), hi hf,
    hi (G := fun r ↦ ψ (r (0, 1))) (by fun_prop), this]
  congr 2
  exact sum_congr rfl fun l _ ↦ (hi (G := fun r ↦ f r * ψ (r (0, l))) (by fun_prop)).symm

/-- The case of two replicas:
`E[φ(R (0, 1)) ψ(R (0, 2))]` is the average of `E[φ(R (0, 1))] E[ψ(R (0, 1))]` and of
`E[φ(R (0, 1)) ψ(R (0, 1))]`, for bounded measurable `φ` and `ψ`. -/
theorem integral_mul_eq_of_two_replicas (h : GhirlandaGuerra ρ) {φ ψ : E → ℝ}
    (hφ : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) (hψ : Measurable ψ)
    (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ r, φ (r (0, 1)) * ψ (r (0, 2)) ∂ρ =
      1 / 2 * ((∫ r, φ (r (0, 1)) ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
        1 / 2 * ∫ r, φ (r (0, 1)) * ψ (r (0, 1)) ∂ρ := by
  obtain ⟨C, hC⟩ := hφb
  have key := h 2 one_le_two (fun r ↦ φ (r (0, 1))) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
    (fun r r' hr ↦ congrArg φ (hr (0, 1) (by simp))) ψ hψ hψb
  have hIco : Ico 1 2 = {1} := Nat.Ico_succ_singleton 1
  rwa [hIco, sum_singleton, Nat.cast_ofNat] at key

/-- If `R (0, 1) = R (0, 2)` almost everywhere, then `E[ψ(R (0, 1))²] = E[ψ(R (0, 1))]²` for every
bounded measurable `ψ`. When `ρ` is a probability measure, this says that `ψ(R (0, 1))` has variance
`0`. -/
theorem integral_sq_eq_sq_integral (h : GhirlandaGuerra ρ) (h₀ : ∀ᵐ r ∂ρ, r (0, 1) = r (0, 2))
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ r, ψ (r (0, 1)) ^ 2 ∂ρ = (∫ r, ψ (r (0, 1)) ∂ρ) ^ 2 := by
  have key := h.integral_mul_eq_of_two_replicas hψ hψb hψ hψb
  have h₂ : ∫ r, ψ (r (0, 1)) * ψ (r (0, 2)) ∂ρ = ∫ r, ψ (r (0, 1)) * ψ (r (0, 1)) ∂ρ :=
    integral_congr_ae (h₀.mono fun r hr ↦ by simp only [hr])
  simp only [sq]
  linarith

end GhirlandaGuerra

/-- If all entries `R (0, l)`, `l ≠ 0`, are almost surely equal to the same constant, then the array
satisfies the Ghirlanda–Guerra identities. -/
theorem ghirlandaGuerra_of_ae_eq_const [IsProbabilityMeasure ρ] {c : E}
    (hc : ∀ l ≠ 0, ∀ᵐ r ∂ρ, r (0, l) = c) : GhirlandaGuerra ρ := by
  intro n hn f _ _ _ ψ _ _
  have hψ {l : ℕ} (hl : l ≠ 0) : ∫ r, f r * ψ (r (0, l)) ∂ρ = (∫ r, f r ∂ρ) * ψ c := by
    rw [← integral_mul_const]
    exact integral_congr_ae ((hc l hl).mono fun r hr ↦ by simp only [hr])
  have h₁ : ∫ r, ψ (r (0, 1)) ∂ρ = ψ c := by
    rw [integral_congr_ae ((hc 1 one_ne_zero).mono fun r hr ↦ congrArg ψ hr)]
    simp
  rw [hψ (by omega), h₁, sum_congr rfl fun l hl ↦ hψ (by grind), sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_sub hn]
  field

end TauCeti.Probability
