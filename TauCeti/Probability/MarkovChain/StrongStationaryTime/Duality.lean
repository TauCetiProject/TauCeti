/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.MarkovChain.Filtered.Randomized
public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.MarkovChain.Filtered.Path
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Strong stationary times from a dual chain

A strong stationary time of a chain `X` is often found by watching a second, simpler process `D`
that records how much of the starting point has been forgotten: the set of coordinates that have
been resampled, or the position of a marked card. The record is useful when, given the history of
`D` up to time `t`, the state `X t` has a law `Λ (D t)` depending only on the present value of `D`.
If this law is the target `π` whenever `D` lies in a set `A`, then the first time `D` enters `A`
is a strong stationary time for `π`.

This file proves that statement from a one-step condition. The pair `(D, X)` is a Markov chain with
kernel `K`, the *link* `Λ` is a Markov kernel from records to states, and the condition is that one
step of the pair started from the record `d` and a state of law `Λ d` gives a record moved by a
kernel `Q` together with a state of law `Λ` at the new record:

```text
K ∘ₖ (id ×ₖ Λ) = (id ×ₖ Λ) ∘ₖ Q.
```

This is the *strong stationary duality* of Diaconis and Fill. The kernel `Q`, the transition kernel
of the record, is Markov automatically. The condition is usually checked for a pair driven by
common noise, and the second theorem takes it in that form.

## Main statements

* `TauCeti.Probability.IsMarkovChain.isStrongStationaryTime_hittingAfter`: for a Markov chain of
  pairs satisfying the duality condition, the first time the record enters a set on which the link
  is `π` is a strong stationary time for `π`.
* `TauCeti.Probability.isStrongStationaryTime_hittingAfter_randomizedChain`: the same for a record
  and a state driven by common independent noise.
* `TauCeti.Probability.map_prod_eq_map_compProd_of_eq_sum`: the link condition for noise-driven
  updates may be checked on finitely many pieces of the noise on which the new record is constant.

## References

* P. Diaconis and J. A. Fill, *Strong stationary times via a new form of duality*, Ann. Probab. 18
  (1990), 1483–1522.
* L. C. G. Rogers and J. W. Pitman, *Markov functions*, Ann. Probab. 9 (1981), 573–582, for the
  conditional law of the state given the history of the record.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Chapter 6.
-/

public section

open MeasureTheory ProbabilityTheory Function Set

namespace TauCeti.Probability

variable {Ω D S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace D] [MeasurableSpace S]

section Pair

variable {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → D × S} {μ : Measure Ω}
  {K : Kernel (D × S) (D × S)} [IsMarkovKernel K] {Q : Kernel D D} {Λ : Kernel D S}
  [IsMarkovKernel Λ] {A : Set D}

/-- **The state given the history of the record.** On the event that the record has not entered `A`
before time `n`, the pair `(D n, X n)` has the law of a record followed by a state drawn from the
link. -/
private theorem exists_map_restrict_eq_compProd (hZ : IsMarkovChain ℱ Z K μ)
    (hK : K ∘ₖ (Kernel.id ×ₖ Λ) = (Kernel.id ×ₖ Λ) ∘ₖ Q)
    (h₀ : μ.map (Z 0) = μ.map (fun ω ↦ (Z 0 ω).1) ⊗ₘ Λ) (hA : MeasurableSet A) (n : ℕ) :
    ∃ ν : Measure D, SFinite ν ∧
      (μ.restrict {ω | ∀ s < n, (Z s ω).1 ∉ A}).map (Z n) = ν ⊗ₘ Λ := by
  have := hZ.isFiniteMeasure
  -- The record moves by a Markov kernel, the first marginal of the duality condition.
  have hQ : IsMarkovKernel Q := by
    have h : (K ∘ₖ (Kernel.id ×ₖ Λ)).fst = Q := by
      rw [hK, Kernel.fst_comp, Kernel.fst_prod, Kernel.id_comp]
    exact h ▸ inferInstance
  induction n with
  | zero => exact ⟨_, inferInstance, by simpa using h₀⟩
  | succ n ih =>
    obtain ⟨ν, _, hν⟩ := ih
    refine ⟨Q ∘ₘ ν.restrict Aᶜ, inferInstance, ?_⟩
    have hAc : MeasurableSet (Prod.fst ⁻¹' Aᶜ : Set (D × S)) := measurable_fst hA.compl
    have hsplit : {ω | ∀ s < n + 1, (Z s ω).1 ∉ A} =
        Z n ⁻¹' (Prod.fst ⁻¹' Aᶜ) ∩ {ω | ∀ s < n, (Z s ω).1 ∉ A} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
        Nat.forall_lt_succ_right, and_comm]
    have hE : MeasurableSet[ℱ n] {ω | ∀ s < n + 1, (Z s ω).1 ∉ A} := by
      simp only [ofPred_forall]
      exact .iInter fun s ↦ .iInter fun hs ↦
        ℱ.mono (Nat.lt_succ_iff.1 hs) _ (hZ.adapted s hAc)
    -- Restrict the law at time `n` to records outside `A`, then take one step.
    have hrestrict : (μ.restrict {ω | ∀ s < n + 1, (Z s ω).1 ∉ A}).map (Z n) =
        ν.restrict Aᶜ ⊗ₘ Λ := by
      rw [hsplit, ← Measure.restrict_restrict (hZ.adapted.measurable hAc),
        ← Measure.restrict_map hZ.adapted.measurable hAc, hν, Measure.compProd_restrict_left _ _
          hA.compl, prod_univ]
    rw [hZ.map_restrict_add n 1 hE, pow_one, hrestrict, Measure.compProd_eq_comp_prod,
      Measure.compProd_eq_comp_prod, Measure.comp_assoc, hK, Measure.comp_assoc]

/-- **Strong stationary duality** (Diaconis–Fill). Let `(D, X)` be a Markov chain of pairs with
kernel `K`, and let `Λ` be a link such that one step of the pair from the record `d` and a state of
law `Λ d` is one step of a kernel `Q` for the record followed by a state drawn from `Λ` at the new
record. If this also holds at time `0`, and `Λ d = π` for every record `d ∈ A`, then the first time
the record enters `A` is a strong stationary time of `X` for `π`. -/
theorem IsMarkovChain.isStrongStationaryTime_hittingAfter (hZ : IsMarkovChain ℱ Z K μ)
    (hK : K ∘ₖ (Kernel.id ×ₖ Λ) = (Kernel.id ×ₖ Λ) ∘ₖ Q)
    (h₀ : μ.map (Z 0) = μ.map (fun ω ↦ (Z 0 ω).1) ⊗ₘ Λ) (hA : MeasurableSet A) {π : Measure S}
    (hπ : ∀ d ∈ A, Λ d = π) :
    IsStrongStationaryTime ℱ (fun n ω ↦ (Z n ω).2) π
      (fun ω ↦ hittingAfter (fun n ↦ (Z n ω).1) A 0) μ := by
  have hD : Adapted ℱ fun n ω ↦ (Z n ω).1 := fun n ↦ measurable_fst.comp (hZ.adapted n)
  refine ⟨hD.isStoppingTime_hittingAfter hA, fun n B hB ↦ ?_⟩
  obtain ⟨ν, _, hν⟩ := exists_map_restrict_eq_compProd hZ hK h₀ hA n
  -- The time is `n` when the record is outside `A` before time `n` and in `A` at time `n`.
  have hτ : {ω | hittingAfter (fun k ↦ (Z k ω).1) A 0 = (n : WithTop ℕ)} =
      Z n ⁻¹' (A ×ˢ univ) ∩ {ω | ∀ s < n, (Z s ω).1 ∉ A} := by
    ext ω
    rw [mem_ofPred_eq, Nat.cast_withTop, hittingAfter_eq_iff]
    simp
  have key {C : Set S} (hC : MeasurableSet C) :
      μ (Z n ⁻¹' (A ×ˢ C) ∩ {ω | ∀ s < n, (Z s ω).1 ∉ A}) = ∫⁻ d in A, Λ d C ∂ν := by
    rw [← Measure.compProd_apply_prod hA hC, ← hν,
      Measure.map_apply hZ.adapted.measurable (hA.prod hC),
      Measure.restrict_apply (hZ.adapted.measurable (hA.prod hC))]
  have hinter : {ω | hittingAfter (fun k ↦ (Z k ω).1) A 0 = (n : WithTop ℕ)} ∩
      (fun ω ↦ (Z n ω).2) ⁻¹' B = Z n ⁻¹' (A ×ˢ B) ∩ {ω | ∀ s < n, (Z s ω).1 ∉ A} := by
    rw [hτ]
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
    tauto
  rw [hinter, hτ, key hB, key .univ, setLIntegral_congr_fun hA fun d hd ↦ by rw [hπ d hd]]
  simp [mul_comm]

end Pair

section Randomized

variable {ξ : Type*} [MeasurableSpace ξ] {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}
  {h : D → ξ → D} {f : S → ξ → S} {Λ : Kernel D S} [IsMarkovKernel Λ] {A : Set D} {d₀ : D} {x : S}

omit [MeasurableSpace D] [MeasurableSpace S] [MeasurableSpace ξ] in
/-- Two chains driven by the same noise form the chain of pairs driven by that noise. -/
private theorem randomizedChain_prodMk (u : ℕ → ξ) (n : ℕ) :
    randomizedChain (fun _ ↦ (d₀, x)) (fun p v ↦ (h p.1 v, f p.2 v)) u n =
      (randomizedChain (fun _ ↦ d₀) h u n, randomizedChain (fun _ ↦ x) f u n) := by
  induction n with
  | zero => simp only [randomizedChain_zero]
  | succ n ih => simp only [randomizedChain_succ, ih]

omit [IsMarkovKernel Λ] in
/-- **Checking the link one piece of noise at a time.** Split the noise law into finitely many
pieces on each of which the updated record is constant. The link condition at the record `d` holds
as soon as, on each piece, updating a state of law `Λ d` gives the law `Λ` at the new record. -/
theorem map_prod_eq_map_compProd_of_eq_sum [SFinite ρ] [IsSFiniteKernel Λ] {J : Type*}
    {s : Finset J} {η : J → Measure ξ} [∀ j, SFinite (η j)] {e : J → D} {d : D}
    (hh : Measurable (h d)) (hf : Measurable (uncurry f)) (hρ : ρ = ∑ j ∈ s, η j)
    (he : ∀ j ∈ s, ∀ᵐ v ∂η j, h d v = e j)
    (hs : ∀ j ∈ s, ((Λ d).prod (η j)).map (uncurry f) = η j univ • Λ (e j)) :
    ((Λ d).prod ρ).map (fun p ↦ (h d p.2, f p.1 p.2)) = ρ.map (h d) ⊗ₘ Λ := by
  classical
  have hF : Measurable fun p : S × ξ ↦ (h d p.2, f p.1 p.2) :=
    (hh.comp measurable_snd).prodMk hf
  -- On one piece the updated record is the constant `e j`.
  have hpiece (j : J) (hj : j ∈ s) :
      ((Λ d).prod (η j)).map (fun p ↦ (h d p.2, f p.1 p.2)) = (η j).map (h d) ⊗ₘ Λ := by
    have hae : (fun p : S × ξ ↦ (h d p.2, f p.1 p.2)) =ᵐ[(Λ d).prod (η j)]
        Prod.mk (e j) ∘ uncurry f := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (he j hj)] with p hp
      rw [hp, comp_apply, uncurry_def]
    rw [Measure.map_congr hae, ← Measure.map_map measurable_prodMk_left hf, hs j hj,
      Measure.map_congr (he j hj), Measure.map_const, Measure.compProd_smul_left,
      Measure.dirac_compProd, Measure.map_smul _ measurable_prodMk_left.aemeasurable]
  subst hρ
  clear he hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have : SFinite (∑ j ∈ s, η j) :=
      Finset.sum_induction _ SFinite (fun _ _ _ _ ↦ inferInstance) inferInstance
        fun _ _ ↦ inferInstance
    rw [Finset.sum_insert hj, Measure.prod_add, Measure.map_add _ _ hF, Measure.map_add _ _ hh,
      Measure.compProd_add_left, hpiece j (Finset.mem_insert_self _ _),
      ih fun i hi ↦ hpiece i (Finset.mem_insert_of_mem hi)]

/-- **Strong stationary duality for chains driven by noise.** A record `D`, started at `d₀` and
updated by `h`, and a state `X`, started at `x` and updated by `f`, are driven by the same
independent noises of law `ρ`. Suppose that, for a state of law `Λ d` and an independent noise, the
updated record and state have the law of the updated record followed by a state drawn from the
link `Λ` at it, that `Λ d₀` is the point mass at `x`, and that `Λ d = π` for every record `d ∈ A`.
Then the first time the record enters `A` is a strong stationary time of `X` for `π`, relative to
the filtration generated by the noise. -/
theorem isStrongStationaryTime_hittingAfter_randomizedChain (hU : ∀ n, Measurable (U n))
    (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U (n + 1)) ρ P) (hh : Measurable (uncurry h))
    (hf : Measurable (uncurry f))
    (hlink : ∀ d, ((Λ d).prod ρ).map (fun p ↦ (h d p.2, f p.1 p.2)) = ρ.map (h d) ⊗ₘ Λ)
    (h₀ : Λ d₀ = Measure.dirac x) (hA : MeasurableSet A) {π : Measure S}
    (hπ : ∀ d ∈ A, Λ d = π) :
    IsStrongStationaryTime (Filtration.naturalOfMeasurable U hU)
      (fun n ω ↦ randomizedChain (fun _ ↦ x) f (fun i ↦ U i ω) n) π
      (fun ω ↦ hittingAfter (randomizedChain (fun _ ↦ d₀) h fun i ↦ U i ω) A 0) P := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  have hF : Measurable (uncurry fun (p : D × S) (v : ξ) ↦ (h p.1 v, f p.2 v)) :=
    (hh.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  -- The kernels of the pair and of the record.
  let K : Kernel (D × S) (D × S) :=
    (Kernel.id ×ₖ Kernel.const _ ρ).map (uncurry fun p v ↦ (h p.1 v, f p.2 v))
  let Q : Kernel D D := (Kernel.id ×ₖ Kernel.const _ ρ).map (uncurry h)
  have hKapp (p : D × S) : K p = ρ.map fun v ↦ (h p.1 v, f p.2 v) :=
    Kernel.map_id_prod_const_apply ρ _ hF p
  have hQapp (d : D) : Q d = ρ.map (h d) := Kernel.map_id_prod_const_apply ρ _ hh d
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hF
  have hZ := isMarkovChain_randomizedChain (g := fun _ : ξ ↦ (d₀, x)) measurable_const hF hU
    hindep hlaw fun p ↦ (hKapp p).symm
  have hK : K ∘ₖ (Kernel.id ×ₖ Λ) = (Kernel.id ×ₖ Λ) ∘ₖ Q := by
    ext1 d
    -- A state drawn from the link and an independent noise, with the record `d` carried along.
    have hprod : ((Measure.dirac d).prod (Λ d)).prod ρ =
        ((Λ d).prod ρ).map (Prod.map (Prod.mk d) id) := by
      rw [Measure.dirac_prod, ← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id,
        Measure.map_id]
    rw [Kernel.comp_apply, Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, hQapp, ← hlink d,
      Kernel.prod_apply, Kernel.id_apply, ← Measure.map_comp _ _ hF,
      ← Measure.compProd_eq_comp_prod, Measure.compProd_const, hprod,
      Measure.map_map hF (by fun_prop)]
    rfl
  have hdual := hZ.isStrongStationaryTime_hittingAfter hK ?_ hA hπ
  · simpa only [randomizedChain_prodMk] using hdual
  · simp only [randomizedChain_zero, Measure.map_const, measure_univ, one_smul]
    rw [Measure.dirac_compProd, h₀, Measure.map_dirac' (by fun_prop)]

end Randomized

end TauCeti.Probability
