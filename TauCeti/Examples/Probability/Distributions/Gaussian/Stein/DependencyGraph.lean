/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomSums.Symmetry

/-!
# Independence outside each neighbourhood does not give the dependency-graph bound

The bound `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph`, in terms of the largest
neighbourhood size `D`, assumes a dependency graph: any two subfamilies with no index of one in
the neighbourhood of an index of the other are independent. This file shows that the weaker
hypothesis that each `Xᵢ` is independent of the variables outside its neighbourhood, which is
the hypothesis of `TauCeti.Probability.wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods`,
does not suffice.

Let `ζ` and `ε a`, for `a` in a finite type `κ` with `m` elements, be independent Rademacher
signs, given as one family `ξ` indexed by `Option κ` with `ζ = ξ none` and `ε a = ξ (some a)`.
The family `signPair ξ` has the two members `ε a` and `ζ ε a` for each `a`, and the neighbourhood
`pairNeighbourhood (a, b)` of either is the pair of index `a`. Then:

* the neighbourhoods contain their index, are symmetric and have two elements, and each member is
  independent of the members outside its neighbourhood (`indepFun_signPair_compl`);
* for `m ≥ 2` the neighbourhoods are not a dependency graph (`not_isDependencyGraph_signPair`):
  the product of the four members of two pairs is `ζ² = 1`, while each pair has product of mean
  `E ζ = 0`;
* every member is centred with finite fourth moment, and `s² = Var(∑ Xᵢ) = 2m`
  (`variance_sum_signPair`);
* since `∑ Xᵢ = (1 + ζ) ∑ₐ ε a` vanishes when `ζ = -1`, `E |∑ Xᵢ / s| ≤ 1/√2`, so by
  Kantorovich–Rubinstein weak duality with the `1`-Lipschitz function `|x|` the law of `∑ Xᵢ / s`
  is at `W₁` distance at least `E |Z| - 1/√2 = √(2/π) - 1/√2 > 0.0907` from the standard normal
  law, for every `m ≥ 1` (`ofReal_sub_le_wassersteinEDist_signPair`);
* the right side of the dependency-graph bound with `D = 2` is `(4 + 8 √(2/π)) / √(2m)`, which is
  smaller once `2m ≥ 13084`, so the conclusion of the bound fails
  (`not_wassersteinEDist_le_signPair`).

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Definition 3.1 and Theorem 3.5, whose proof uses the independence of pairs of subfamilies.
-/

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.DependencyGraph

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ξ : Option κ → Ω → ℝ}

/-- The sign pairs: from the signs `ζ = ξ none` and `ε a = ξ (some a)`, the pair of index `a`
consists of `signPair ξ (a, false) = ε a` and `signPair ξ (a, true) = ζ ε a`. -/
def signPair (ξ : Option κ → Ω → ℝ) (i : κ × Bool) (ω : Ω) : ℝ :=
  (if i.2 then ξ none ω else 1) * ξ (some i.1) ω

@[simp] theorem signPair_false (a : κ) (ω : Ω) : signPair ξ (a, false) ω = ξ (some a) ω := by
  simp [signPair]

@[simp] theorem signPair_true (a : κ) (ω : Ω) :
    signPair ξ (a, true) ω = ξ none ω * ξ (some a) ω := by
  simp [signPair]

/-- The neighbourhood of an index of `signPair` is its pair: `pairNeighbourhood (a, b)` consists of
`(a, false)` and `(a, true)`. -/
def pairNeighbourhood (i : κ × Bool) : Finset (κ × Bool) :=
  {i.1} ×ˢ Finset.univ

@[simp] theorem mem_pairNeighbourhood {i j : κ × Bool} : j ∈ pairNeighbourhood i ↔ j.1 = i.1 := by
  rw [pairNeighbourhood, Finset.mem_product]
  simp

@[simp] theorem card_pairNeighbourhood (i : κ × Bool) : (pairNeighbourhood i).card = 2 := by
  simp [pairNeighbourhood]

/-- The neighbourhoods contain their index and are symmetric. -/
example (i j : κ × Bool) :
    i ∈ pairNeighbourhood i ∧ (j ∈ pairNeighbourhood i ↔ i ∈ pairNeighbourhood j) := by
  simp [eq_comm]

private theorem aemeasurable_signPair (hm : ∀ k, AEMeasurable (ξ k) P) (i : κ × Bool) :
    AEMeasurable (signPair ξ i) P := by
  unfold signPair
  split_ifs
  · exact (hm none).mul (hm _)
  · exact aemeasurable_const.mul (hm _)

/-- A member of a pair is `±1` almost surely. -/
private theorem ae_abs_signPair (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P)
    (i : κ × Bool) : ∀ᵐ ω ∂P, |signPair ξ i ω| = 1 := by
  filter_upwards [(hlaw none).ae_norm_eq_one_of_rademacherMeasure,
    (hlaw (some i.1)).ae_norm_eq_one_of_rademacherMeasure] with ω h₀ h₁
  rw [Real.norm_eq_abs] at h₀ h₁
  unfold signPair
  split_ifs <;> simp [abs_mul, h₀, h₁]

/-- The sign `ζ` is independent of the family `(ε a)ₐ`. -/
private theorem indepFun_none_some (hξ : iIndepFun ξ P) (hm : ∀ k, AEMeasurable (ξ k) P) :
    IndepFun (ξ none) (fun ω (c : κ) ↦ ξ (some c) ω) P :=
  (hξ.indepFun_compl_singleton hm none).symm.comp (φ := id)
    (ψ := fun (z : {k // k ≠ none} → ℝ) c ↦ z ⟨some c, Option.some_ne_none c⟩) measurable_id
    (by fun_prop)

section Independence

variable [Countable κ]

/-- Multiplying the sign `ε a` by the independent sign `ζ` keeps the family of signs
independent: the multiplier `ζ` is independent of the symmetric signs `ε`, so the joint law of
`ζ` and the multiplied signs is that of `ζ` and `ε`. -/
private theorem iIndepFun_twist [DecidableEq κ] (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) (a : κ) :
    iIndepFun (fun k ω ↦ if k = some a then ξ none ω * ξ (some a) ω else ξ k ω) P := by
  have hm (k : Option κ) : AEMeasurable (ξ k) P := (hlaw k).aemeasurable
  -- the multipliers: `ζ` at `a` and `1` elsewhere
  let U : κ → Ω → ℝ := fun c ω ↦ if c = a then ξ none ω else 1
  have hε : iIndepFun (fun c ω ↦ ξ (some c) ω) P := hξ.precomp (Option.some_injective κ)
  have hsym (c : κ) : SymmetricLaw ℝ (fun ω ↦ ξ (some c) ω) P :=
    symmetricLaw_real_iff.2 ⟨hm _, by rw [(hlaw _).map_eq]; infer_instance⟩
  have hU : IndepFun (fun ω c ↦ U c ω) (fun ω c ↦ ξ (some c) ω) P :=
    (indepFun_none_some hξ hm).comp (φ := fun z c ↦ if c = a then z else 1) (ψ := id)
      (Measurable.of_eval fun c ↦ by split_ifs <;> fun_prop) measurable_id
  have hUm (c : κ) : AEMeasurable (U c) P := by
    by_cases hc : c = a
    · simpa [U, hc] using hm none
    · simp [U, hc]
  have hunit (c : κ) : ∀ᵐ ω ∂P, ‖U c ω‖ = 1 := by
    by_cases hc : c = a
    · simpa [U, hc] using (hlaw none).ae_norm_eq_one_of_rademacherMeasure
    · simp [U, hc]
  have hd := hε.randomize_joint_with_multipliers hsym hU hUm hunit
  -- read the twisted family and `ξ` off the multipliers and the (multiplied) signs
  let F : (κ → ℝ) × (κ → ℝ) → Option κ → ℝ := fun p k ↦ k.elim (p.1 a) p.2
  have hF : Measurable F := Measurable.of_eval fun k ↦ by
    cases k
    exacts [(measurable_pi_apply a).comp measurable_fst,
      (measurable_pi_apply _).comp measurable_snd]
  refine hξ.of_identDistrib ?_
  convert (hd.comp hF).symm using 1 <;> ext ω k <;> rcases k with _ | c
  all_goals first
    | by_cases hc : c = a <;> simp [F, U, hc]
    | simp [F, U]

/-- **Independence outside each neighbourhood.** Each member of `signPair ξ` is independent of
the members outside its pair. -/
theorem indepFun_signPair_compl (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) (i : κ × Bool) :
    IndepFun (signPair ξ i) (fun ω (j : {j // j ∉ pairNeighbourhood i}) ↦ signPair ξ j ω) P := by
  classical
  obtain ⟨a, b⟩ := i
  -- `σ` is `ξ` with the sign `ε a` replaced by `signPair ξ (a, b)`; it is independent
  let σ : Option κ → Ω → ℝ := fun k ω ↦ if k = some a then signPair ξ (a, b) ω else ξ k ω
  have hσ : iIndepFun σ P := by
    cases b
    · convert hξ using 1
      ext k ω
      by_cases h : k = some a <;> simp [σ, h]
    · convert iIndepFun_twist hξ hlaw a using 1
      simp [σ]
  have hσm (k : Option κ) : AEMeasurable (σ k) P := by
    by_cases hk : k = some a
    · simpa [σ, hk] using aemeasurable_signPair (fun k ↦ (hlaw k).aemeasurable) (a, b)
    · simpa [σ, hk] using (hlaw k).aemeasurable
  have hj (j : {j // j ∉ pairNeighbourhood (a, b)}) : some j.val.1 ≠ some a := by
    simpa using j.property
  -- `σ (some a)` is independent of the other coordinates of `σ`, which determine the members
  -- outside the pair of index `a`
  have key : IndepFun (σ (some a))
      (fun ω (j : {j // j ∉ pairNeighbourhood (a, b)}) ↦
        (if j.val.2 then σ none ω else 1) * σ (some j.val.1) ω) P :=
    (hσ.indepFun_compl_singleton hσm (some a)).symm.comp (φ := id)
      (ψ := fun (z : {k // k ≠ some a} → ℝ) j ↦
        (if j.val.2 then z ⟨none, (Option.some_ne_none a).symm⟩ else 1) * z ⟨some j.val.1, hj j⟩)
      measurable_id (Measurable.of_eval fun j ↦ by split_ifs <;> fun_prop)
  convert key using 1
  · ext ω
    simp [σ]
  · ext ω j
    have hja : j.val.1 ≠ a := by simpa using j.property
    simp [σ, signPair, hja]

end Independence

/-- **Not a dependency graph.** With at least two pairs, the pairs are not independent: the
product of the four members of two pairs is `ζ² = 1`, while the product of each pair, `ζ ε²`, has
mean `0`. -/
theorem not_isDependencyGraph_signPair (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) {a c : κ}
    (hac : a ≠ c) :
    ¬ IsDependencyGraph P (signPair ξ) pairNeighbourhood := by
  intro hN
  have := (hlaw none).isProbabilityMeasure
  have hm (k : Option κ) : AEMeasurable (ξ k) P := (hlaw k).aemeasurable
  have hfa : (a, false) ∈ pairNeighbourhood (a, false) := by simp
  have hta : (a, true) ∈ pairNeighbourhood (a, false) := by simp
  have hfc : (c, false) ∈ pairNeighbourhood (c, false) := by simp
  have htc : (c, true) ∈ pairNeighbourhood (c, false) := by simp
  have hAB : ∀ x ∈ pairNeighbourhood (a, false), ∀ y ∈ pairNeighbourhood (c, false),
      y ∉ pairNeighbourhood x := by
    simp only [mem_pairNeighbourhood]
    rintro x rfl y rfl
    exact Ne.symm hac
  have hind : IndepFun (fun ω ↦ signPair ξ (a, false) ω * signPair ξ (a, true) ω)
      (fun ω ↦ signPair ξ (c, false) ω * signPair ξ (c, true) ω) P :=
    (hN.indepFun _ _ hAB).comp
      (φ := fun z : pairNeighbourhood (a, false) → ℝ ↦ z ⟨_, hfa⟩ * z ⟨_, hta⟩)
      (ψ := fun z : pairNeighbourhood (c, false) → ℝ ↦ z ⟨_, hfc⟩ * z ⟨_, htc⟩)
      (by fun_prop) (by fun_prop)
  have hmeas (d : κ) : AEStronglyMeasurable
      (fun ω ↦ signPair ξ (d, false) ω * signPair ξ (d, true) ω) P :=
    ((aemeasurable_signPair hm _).mul (aemeasurable_signPair hm _)).aestronglyMeasurable
  have h := hind.integral_fun_mul_eq_mul_integral (hmeas a) (hmeas c)
  simp only [signPair_false, signPair_true] at h
  have hsq (k : Option κ) := (hlaw k).ae_sq_eq_one_of_rademacherMeasure
  -- each pair has product `ζ` of mean `0`, while the four members multiply to `1`
  have hpair (d : κ) : ∫ ω, ξ (some d) ω * (ξ none ω * ξ (some d) ω) ∂P = 0 := by
    rw [integral_congr_ae ((hsq (some d)).mono fun ω h ↦ show _ = ξ none ω by
      linear_combination ξ none ω * h), (hlaw none).integral_rademacherMeasure]
  have hfour : ∫ ω, ξ (some a) ω * (ξ none ω * ξ (some a) ω) *
      (ξ (some c) ω * (ξ none ω * ξ (some c) ω)) ∂P = 1 := by
    refine integral_eq_const ?_
    filter_upwards [hsq none, hsq (some a), hsq (some c)] with ω h₀ ha hc
    linear_combination (ξ (some a) ω ^ 2 * ξ (some c) ω ^ 2) * h₀ + ξ (some c) ω ^ 2 * ha + hc
  rw [hfour, hpair, hpair] at h
  norm_num at h

section Moments

/-- The sum of the pairs is `(1 + ζ) ∑ₐ ε a`. -/
theorem sum_signPair [Fintype κ] (ω : Ω) :
    ∑ i, signPair ξ i ω = (1 + ξ none ω) * ∑ a, ξ (some a) ω := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Fintype.sum_bool, signPair_true, signPair_false]
  ring

/-- Each member of a pair is centred. -/
theorem integral_signPair (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) (i : κ × Bool) : ∫ ω, signPair ξ i ω ∂P = 0 := by
  obtain ⟨a, _ | _⟩ := i
  · simpa using (hlaw (some a)).integral_rademacherMeasure
  · have hind : IndepFun (ξ none) (ξ (some a)) P :=
      (indepFun_none_some hξ fun k ↦ (hlaw k).aemeasurable).comp measurable_id
        (measurable_pi_apply a)
    simp only [signPair_true]
    rw [hind.integral_fun_mul_eq_mul_integral (hlaw none).aemeasurable.aestronglyMeasurable
      (hlaw (some a)).aemeasurable.aestronglyMeasurable, (hlaw none).integral_rademacherMeasure,
      zero_mul]

/-- Each member of a pair has a finite fourth moment. -/
theorem memLp_signPair (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) (i : κ × Bool) :
    MemLp (signPair ξ i) 4 P := by
  have := (hlaw none).isProbabilityMeasure
  exact .of_bound (aemeasurable_signPair (fun k ↦ (hlaw k).aemeasurable) i).aestronglyMeasurable
    1 ((ae_abs_signPair hlaw i).mono fun ω h ↦ by rw [Real.norm_eq_abs, h])

/-- The sign `ζ` is independent of the sum `T = ∑ₐ ε a`. -/
private theorem indepFun_none_sum [Fintype κ] (hξ : iIndepFun ξ P)
    (hm : ∀ k, AEMeasurable (ξ k) P) :
    IndepFun (ξ none) (fun ω ↦ ∑ a, ξ (some a) ω) P :=
  (indepFun_none_some hξ hm).comp (φ := id) (ψ := fun z : κ → ℝ ↦ ∑ c, z c) measurable_id
    (by fun_prop)

/-- The sum `T = ∑ₐ ε a` of the independent signs is centred, with `E T² = m`. -/
private theorem integral_sum_some [Fintype κ] (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) :
    ∫ ω, ∑ a, ξ (some a) ω ∂P = 0 ∧
      ∫ ω, (∑ a, ξ (some a) ω) ^ 2 ∂P = Fintype.card κ := by
  have := (hlaw none).isProbabilityMeasure
  have hmean : ∫ ω, ∑ a, ξ (some a) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun a _ ↦
      ((hlaw (some a)).memLp_rademacherMeasure 1).integrable le_rfl]
    exact Finset.sum_eq_zero fun a _ ↦ (hlaw (some a)).integral_rademacherMeasure
  refine ⟨hmean, ?_⟩
  have hε : iIndepFun (fun c ω ↦ ξ (some c) ω) P := hξ.precomp (Option.some_injective κ)
  have hsum : (fun ω ↦ ∑ a, ξ (some a) ω) = ∑ a, ξ (some a) := by ext; simp
  rw [← variance_of_integral_eq_zero (by fun_prop) hmean, hsum,
    IndepFun.variance_sum (fun a _ ↦ (hlaw (some a)).memLp_rademacherMeasure 2)
      fun a _ c _ hac ↦ hε.indepFun hac]
  simp [fun a ↦ (hlaw (some a)).variance_rademacherMeasure]

/-- **The variance.** `Var(∑ Xᵢ) = 2m`: the sum `(1 + ζ) T` with `T = ∑ₐ ε a` is centred, and
`E (1 + ζ)² = 2`, `E T² = m`. -/
theorem variance_sum_signPair [Fintype κ] (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) :
    variance (fun ω ↦ ∑ i, signPair ξ i ω) P = √(2 * Fintype.card κ) ^ 2 := by
  have hm (k : Option κ) : AEMeasurable (ξ k) P := (hlaw k).aemeasurable
  obtain ⟨hT, hT2⟩ := integral_sum_some hξ hlaw
  have hZT := indepFun_none_sum hξ hm
  have hSm : AEMeasurable (fun ω ↦ ∑ i, signPair ξ i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ aemeasurable_signPair hm i
  have hmean : ∫ ω, ∑ i, signPair ξ i ω ∂P = 0 := by
    have h1 : IndepFun (fun ω ↦ 1 + ξ none ω) (fun ω ↦ ∑ a, ξ (some a) ω) P :=
      hZT.comp (φ := fun x ↦ 1 + x) (ψ := id) (by fun_prop) measurable_id
    simp_rw [sum_signPair]
    rw [h1.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop), hT, mul_zero]
  rw [variance_of_integral_eq_zero hSm hmean, sq_sqrt (by positivity)]
  simp_rw [sum_signPair, mul_pow]
  have h2 : IndepFun (fun ω ↦ (1 + ξ none ω) ^ 2) (fun ω ↦ (∑ a, ξ (some a) ω) ^ 2) P :=
    hZT.comp (φ := fun x ↦ (1 + x) ^ 2) (ψ := fun x ↦ x ^ 2) (by fun_prop) (by fun_prop)
  rw [h2.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop), hT2,
    (hlaw none).integral_comp_rademacherMeasure fun x ↦ (1 + x) ^ 2]
  norm_num

/-- `E |∑ Xᵢ| ≤ √m`: the sum `(1 + ζ) T` has `E |1 + ζ| = 1` and `E |T| ≤ √(E T²) = √m`. -/
private theorem integral_abs_sum_signPair_le [Fintype κ] (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) :
    ∫ ω, |∑ i, signPair ξ i ω| ∂P ≤ √(Fintype.card κ) := by
  have := (hlaw none).isProbabilityMeasure
  have hm (k : Option κ) : AEMeasurable (ξ k) P := (hlaw k).aemeasurable
  obtain ⟨hT, hT2⟩ := integral_sum_some hξ hlaw
  have hZT := indepFun_none_sum hξ hm
  have hTL : MemLp (fun ω ↦ ∑ a, ξ (some a) ω) 2 P :=
    memLp_finsetSum _ fun a _ ↦ (hlaw (some a)).memLp_rademacherMeasure 2
  have hTvar : variance (fun ω ↦ ∑ a, ξ (some a) ω) P = Fintype.card κ := by
    rw [variance_of_integral_eq_zero (by fun_prop) hT, hT2]
  simp_rw [sum_signPair, abs_mul]
  have h1 : IndepFun (fun ω ↦ |1 + ξ none ω|) (fun ω ↦ |∑ a, ξ (some a) ω|) P :=
    hZT.comp (φ := fun x ↦ |1 + x|) (ψ := fun x ↦ |x|) (by fun_prop) (by fun_prop)
  rw [h1.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop),
    (hlaw none).integral_comp_rademacherMeasure fun x ↦ |1 + x|]
  have := integral_abs_sub_integral_le_sqrt_variance hTL
  simp only [hT, sub_zero, hTvar] at this
  norm_num
  exact this

end Moments

section Wasserstein

variable [Fintype κ]

/-- **The distance from the normal law is bounded below.** For every `m ≥ 1`, the law of
`∑ Xᵢ / s`, with `s = √(2m)`, is at `W₁` distance at least `√(2/π) - 1/√2` from the standard
normal law. -/
theorem ofReal_sub_le_wassersteinEDist_signPair [Nonempty κ] (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) :
    ENNReal.ofReal (√(2 / π) - 1 / √2) ≤
      wassersteinEDist 1 (P.map fun ω ↦ (∑ i, signPair ξ i ω) / √(2 * Fintype.card κ))
        (gaussianReal 0 1) := by
  have := (hlaw none).isProbabilityMeasure
  have hm (k : Option κ) : AEMeasurable (ξ k) P := (hlaw k).aemeasurable
  set s := √(2 * Fintype.card κ) with hs_def
  have hs : 0 < s := sqrt_pos.2 (by positivity)
  have hSm : AEMeasurable (fun ω ↦ ∑ i, signPair ξ i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ aemeasurable_signPair hm i
  have hW : AEMeasurable (fun ω ↦ (∑ i, signPair ξ i ω) / s) P := hSm.div_const s
  have hSint : Integrable (fun ω ↦ ∑ i, signPair ξ i ω) P :=
    integrable_finsetSum _ fun i _ ↦ (memLp_signPair hlaw i).integrable (by norm_num)
  -- weak duality with the `1`-Lipschitz function `-|x|`
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -|x|) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, neg_sub_neg]
    exact (abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)
  have hint : Integrable (fun x : ℝ ↦ -|x|) (P.map fun ω ↦ (∑ i, signPair ξ i ω) / s) :=
    (integrable_map_measure (by fun_prop) hW).2 ((hSint.div_const s).abs.neg)
  have hd := ofReal_integral_sub_integral_le_wassersteinEDist_one hlip hint
    (integrable_abs_gaussianReal 0 1).neg
  rw [integral_map hW (by fun_prop), integral_neg, integral_neg,
    show ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) by simpa using integral_abs_gaussianReal 1] at hd
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hd
  -- `E |∑ Xᵢ / s| ≤ √m / √(2m) = 1/√2`
  have hle : ∫ ω, |(∑ i, signPair ξ i ω) / s| ∂P ≤ 1 / √2 := by
    simp_rw [abs_div, abs_of_pos hs]
    rw [integral_div, div_le_iff₀ hs, hs_def, sqrt_mul zero_le_two, one_div,
      inv_mul_cancel_left₀ (sqrt_pos.2 two_pos).ne']
    exact integral_abs_sum_signPair_le hξ hlaw
  linarith

/-- **The dependency-graph bound fails.** For `m ≥ 6542` pairs, that is `2m ≥ 13084` members,
the conclusion of `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph` with `D = 2` and
`s = √(2m)` is false: its right side `(4 + 8 √(2/π)) / s` is below `√(2/π) - 1/√2`. All its other
hypotheses hold, with each member independent of the members outside its pair. -/
theorem not_wassersteinEDist_le_signPair (hξ : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) rademacherMeasure P) (hcard : 6542 ≤ Fintype.card κ) :
    ¬ wassersteinEDist 1 (P.map fun ω ↦ (∑ i, signPair ξ i ω) / √(2 * Fintype.card κ))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 2 / √(2 * Fintype.card κ) ^ 3 *
          ∑ i, ∫ ω, |signPair ξ i ω| ^ 3 ∂P +
        4 * (2 : ℝ) ^ (3 / 2 : ℝ) / (√π * √(2 * Fintype.card κ) ^ 2) *
          √(∑ i, ∫ ω, signPair ξ i ω ^ 4 ∂P)) := by
  have := (hlaw none).isProbabilityMeasure
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  set m : ℝ := (Fintype.card κ : ℝ) with hm_def
  set s := √(2 * m) with hs_def
  have hm : (6542 : ℝ) ≤ m := by rw [hm_def]; exact_mod_cast hcard
  have hs : 0 < s := sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * m := sq_sqrt (by positivity)
  -- every member is `±1`, so the moment sums are `2m`
  have h3 : ∑ i, ∫ ω, |signPair ξ i ω| ^ 3 ∂P = 2 * m := by
    rw [Finset.sum_congr rfl fun i _ ↦ integral_eq_const ((ae_abs_signPair hlaw i).mono
      fun ω h ↦ by rw [h, one_pow])]
    simp [hm_def, mul_comm]
  have h4 : ∑ i, ∫ ω, signPair ξ i ω ^ 4 ∂P = 2 * m := by
    rw [Finset.sum_congr rfl fun i _ ↦ integral_eq_const ((ae_abs_signPair hlaw i).mono
      fun ω h ↦ by rw [← Even.pow_abs ⟨2, rfl⟩, h, one_pow])]
    simp [hm_def, mul_comm]
  -- the right side is `(4 + 8 √(2/π)) / s`
  have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add two_pos, rpow_one, sqrt_eq_rpow]
  have hrhs : (2 : ℝ) ^ 2 / s ^ 3 * (2 * m) + 4 * (2 : ℝ) ^ (3 / 2 : ℝ) / (√π * s ^ 2) *
      √(2 * m) = (4 + 8 * √(2 / π)) / s := by
    rw [h32, ← hs_def, pow_succ, hs2, sqrt_div zero_le_two]
    field_simp
    linear_combination (4 * √2 * s ^ 2 - 4 * m * √π) * hs2
  -- numerics: `s ≥ √13084 > 114.3853`, `√(2/π) ∈ (0.797884, 0.797885)`, `√2 > 1.41421356`
  have hs' : 114.3853 < s := lt_sqrt_of_sq_lt (by nlinarith)
  have ht := sqrt_two_div_pi_gt_d6
  have ht' := sqrt_two_div_pi_lt_d6
  have h2 : 1 / √2 < 0.70710681 := by
    have : 1.41421356 < √2 := lt_sqrt_of_sq_lt (by norm_num)
    rw [div_lt_iff₀ (sqrt_pos.2 two_pos)]
    linarith
  rw [h3, h4, hrhs, not_le]
  refine lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨?_, by linarith⟩)
    (ofReal_sub_le_wassersteinEDist_signPair hξ hlaw)
  rw [div_lt_iff₀ hs]
  nlinarith

end Wasserstein

/-- The hypotheses are satisfiable: the coordinates of the product of Rademacher laws on
`Option κ → ℝ` are independent Rademacher signs. -/
example [Fintype κ] : iIndepFun (fun (k : Option κ) (ω : Option κ → ℝ) ↦ ω k)
      (Measure.pi fun _ ↦ rademacherMeasure) ∧
    ∀ k, HasLaw (fun ω : Option κ → ℝ ↦ ω k) rademacherMeasure
      (Measure.pi fun _ ↦ rademacherMeasure) :=
  ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun k ↦ (measurePreserving_eval (fun _ : Option κ ↦ rademacherMeasure) k).hasLaw⟩

end TauCeti.Examples.DependencyGraph
