/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Independence of disjoint coordinate restrictions of an infinite product

The coordinates of a product sample are independent, and those of a countable power of one
probability law are moreover identically distributed: they realize an i.i.d. sequence with that law.

The restrictions of a product sample to disjoint index sets are independent, and so are its
selections along maps with disjoint ranges.  The resulting joint-law identities are useful when a
conditionally independent process is split into observed and unobserved coordinates.

When one of two factors has no atoms, the two corresponding coordinates of a product sample are
moreover almost surely different, so a sample can be used to order the indices it is attached to.
For a finite product of σ-finite measures with null singletons, almost every sample has pairwise
distinct coordinates (`TauCeti.Probability.ae_injective_pi`).
A product law pushed forward coordinatewise by measurable maps gives the product of the
pushed-forward marginal laws, and independent random variables with a common law keep their joint
law when they are reindexed along an injective map.

On the product of a probability space with a countable power of a probability law, the first factor
and the coordinates of the second factor are independent
(`TauCeti.Probability.iIndep_comap_fst_comap_eval_prod_infinitePi`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-- Pushing a product law forward coordinatewise by measurable maps gives the product of the
pushed-forward marginal laws. -/
theorem HasLaw.infinitePi_map_pi
    {Ω ι : Type*} {α β : ι → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : Ω → ∀ i, α i} (hX : HasLaw X (Measure.infinitePi μ) P)
    {f : ∀ i, α i → β i} (hf : ∀ i, Measurable (f i)) :
    HasLaw (fun ω i => f i (X ω i)) (Measure.infinitePi fun i => (μ i).map (f i)) P :=
  HasLaw.fun_comp
    ⟨(measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)).aemeasurable,
      Measure.infinitePi_map_pi μ hf⟩ hX

/-- Reindexing independent random variables with a common law along an injective map of the index
set does not change their joint law: for instance, a shifted or partly reversed i.i.d. sequence has
the law of the sequence itself. -/
theorem iIndepFun.map_fun_comp_eq_map_fun {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {X : ι → Ω → β} {μ : Measure β}
    (hX : AEMeasurable (fun ω i => X i ω) P) (h : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P)
    {g : ι → ι} (hg : Function.Injective g) :
    P.map (fun ω i => X (g i) ω) = P.map (fun ω i => X i ω) := by
  rw [((h.precomp hg).hasLaw_infinitePi (fun i => hlaw (g i))
      ((measurable_pi_iff.mpr fun i => measurable_pi_apply (g i)).comp_aemeasurable hX)).map_eq,
    (h.hasLaw_infinitePi hlaw hX).map_eq]

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The coordinates of a sample from the power `Measure.infinitePi fun _ => μ` of a probability
law `μ` are identically distributed, each with law `μ`. -/
theorem identDistrib_eval_infinitePi {ι β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (i j : ι) :
    IdentDistrib (fun x : ι → β => x i) (fun x => x j) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The coordinates of a product sample are independent under the product probability law. -/
theorem iIndepFun_eval_infinitePi (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i (x : ∀ j, α j) => x i) (Measure.infinitePi P) :=
  iIndepFun_infinitePi (X := fun i : ι => (id : α i → α i)) fun _ => measurable_id

/-- Restrictions to disjoint coordinate sets are independent under a product probability law. -/
theorem indepFun_domRestrict_infinitePi (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] {S T : Set ι}
    (hST : Disjoint S T) :
    IndepFun (fun x : ∀ i, α i => S.domRestrict x)
      (fun x : ∀ i, α i => T.domRestrict x) (Measure.infinitePi P) := by
  classical
  let ρ : Measure (∀ i, α i) := Measure.infinitePi P
  have hi : iIndepFun (fun i : ι => fun x : ∀ j, α j => x i) ρ := iIndepFun_eval_infinitePi P
  apply TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hZ := hi.precomp (g := (Subtype.val : ↥(S ∪ T) → ι)) Subtype.val_injective)
    (fun _ _ => measurable_pi_apply _) hST
  · rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact Measurable.of_comap_le le_rfl
  · rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact Measurable.of_comap_le le_rfl

/-- Under a product probability law, the restrictions to two disjoint sets of coordinates have
the product of their marginal laws. -/
@[simp]
theorem infinitePi_map_pair_domRestrict (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] {S T : Set ι}
    (hST : Disjoint S T) :
    (Measure.infinitePi P).map
        (fun x => (S.domRestrict x, T.domRestrict x)) =
      (Measure.infinitePi fun i : S => P i).prod
        (Measure.infinitePi fun i : T => P i) := by
  have hind := indepFun_domRestrict_infinitePi P hST
  have hprod := hind.map_prod_eq_prod_map_map
    (Set.measurable_restrict S).aemeasurable (Set.measurable_restrict T).aemeasurable
  simpa only [Measure.infinitePi_map_restrict'] using hprod

/-- Under a product probability law, selections of coordinates along maps with disjoint ranges are
independent. Neither selection needs to be injective. -/
theorem indepFun_comp_infinitePi {ι κ₁ κ₂ β : Type*} [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] {e : κ₁ → ι} {g : κ₂ → ι}
    (heg : Disjoint (Set.range e) (Set.range g)) :
    IndepFun (fun x : ι → β => fun a => x (e a)) (fun x b => x (g b)) (Measure.infinitePi P) := by
  have hS (a : κ₁) : e a ∈ (Set.range g)ᶜ := Set.disjoint_left.mp heg ⟨a, rfl⟩
  have hφ : Measurable fun (y : ↥(Set.range g)ᶜ → β) a => y ⟨e a, hS a⟩ :=
    Measurable.of_eval fun a => measurable_pi_apply _
  have hψ : Measurable fun (y : ↥(Set.range g) → β) b => y ⟨g b, b, rfl⟩ :=
    Measurable.of_eval fun b => measurable_pi_apply _
  exact (indepFun_domRestrict_infinitePi P disjoint_compl_left).comp hφ hψ

/-- Under a product law, selections along maps with disjoint ranges are independent, and an
injective selection has the product of the selected factors as its law. The first selection need
not be injective. -/
theorem infinitePi_map_pair_comp {ι κ₁ κ₂ β : Type*} [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] {e : κ₁ → ι} {g : κ₂ → ι} (hg : Function.Injective g)
    (heg : Disjoint (Set.range e) (Set.range g)) :
    (Measure.infinitePi P).map (fun x => (fun a => x (e a), fun b => x (g b))) =
      ((Measure.infinitePi P).map fun x a => x (e a)).prod
        (Measure.infinitePi fun b => P (g b)) := by
  rw [(indepFun_comp_infinitePi P heg).map_prod_eq_prod_map_map
    (Measurable.of_eval fun a => measurable_pi_apply _).aemeasurable
    (Measurable.of_eval fun b => measurable_pi_apply _).aemeasurable,
    Measure.map_infinitePi_infinitePi_of_inj hg]

/-- **Two coordinates of a product are almost surely distinct when one law is atomless.** Under a
product of probability laws on a space with a measurable diagonal, two distinct coordinates `i` and
`j` of a sample almost surely take different values as soon as the law at `j` has no atoms. -/
theorem ae_eval_ne_eval_infinitePi {ι β : Type*} [MeasurableSpace β] [MeasurableEq β]
    (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)] {i j : ι} [NullSingletonClass (P j)]
    (hij : i ≠ j) :
    ∀ᵐ x ∂Measure.infinitePi P, x i ≠ x j := by
  have hmeas : Measurable fun x : ι → β => (x i, x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hdiag : MeasurableSet {p : β × β | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hset : {x : ι → β | ¬x i ≠ x j} = (fun x => (x i, x j)) ⁻¹' {p | p.1 = p.2} := by
    ext x
    simp
  rw [ae_iff, hset, ← Measure.map_apply hmeas hdiag, Measure.infinitePi_map_eval_prod hij,
    Measure.prod_apply hdiag]
  simp

/-- An atomless countable product sample has pairwise distinct coordinates almost surely. -/
theorem ae_injective_infinitePi {ι β : Type*} [Countable ι] [MeasurableSpace β] [MeasurableEq β]
    (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)] [∀ i, NullSingletonClass (P i)] :
    ∀ᵐ x ∂Measure.infinitePi P, Function.Injective x := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise]
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · exact (ae_eval_ne_eval_infinitePi P hij).mono fun _ h _ ↦ h

/-- A finite product sample of σ-finite measures with null singletons has pairwise distinct
coordinates almost everywhere. Each factor is equivalent to a probability measure with null
singletons, so this reduces to `TauCeti.Probability.ae_injective_infinitePi`. -/
theorem ae_injective_pi {ι β : Type*} [Fintype ι] [MeasurableSpace β] [MeasurableEq β]
    (P : ι → Measure β) [∀ i, SigmaFinite (P i)] [∀ i, NullSingletonClass (P i)] :
    ∀ᵐ x ∂Measure.pi P, Function.Injective x := by
  by_cases h0 : ∃ i, P i = 0
  · obtain ⟨i, hi⟩ := h0
    have : Measure.pi P = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [this]
  simp only [not_exists] at h0
  have (i : ι) : NeZero (P i) := ⟨h0 i⟩
  have (i : ι) : NullSingletonClass (P i).toFinite :=
    .of_absolutelyContinuous (toFinite_absolutelyContinuous (P i))
  have h : ∀ᵐ x ∂Measure.pi fun i ↦ (P i).toFinite, Function.Injective x := by
    simpa only [Measure.infinitePi_eq_pi] using ae_injective_infinitePi fun i ↦ (P i).toFinite
  exact h.filter_mono
    (Measure.AbsolutelyContinuous.pi fun i ↦ absolutelyContinuous_toFinite (P i)).ae_le

section ProdInfinitePi

open Finset

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The product of a measure with an infinite product of copies of `ν₀` gives a measurable
rectangle with a cylinder in the second factor the product of the measures of its sides. -/
theorem prod_infinitePi_preimage_fst_inter_biInter [MeasurableSpace β] (ν₀ : Measure β)
    [IsProbabilityMeasure ν₀] (A : Set Ω) {B : ℕ → Set β} (hB : ∀ i, MeasurableSet (B i))
    (t : Finset ℕ) :
    μ.prod (Measure.infinitePi fun _ : ℕ => ν₀)
        (Prod.fst ⁻¹' A ∩ ⋂ i ∈ t, (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B i) =
      μ A * ∏ i ∈ t, ν₀ (B i) := by
  have hset : Prod.fst ⁻¹' A ∩ ⋂ i ∈ t, (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B i =
      A ×ˢ Set.pi (t : Set ℕ) B := by
    ext p
    simp [Set.mem_pi]
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => hB i]

/-- On the product of a probability space with an infinite product of copies of a probability
space `ν₀`, the first factor and the coordinates of the second factor are independent. -/
theorem iIndep_comap_fst_comap_eval_prod_infinitePi [IsProbabilityMeasure μ]
    [mβ : MeasurableSpace β] (ν₀ : Measure β) [IsProbabilityMeasure ν₀] :
    iIndep (fun o : Option ℕ => o.elim (mΩ.comap Prod.fst)
      fun i => mβ.comap fun p : Ω × (ℕ → β) => p.2 i)
      (μ.prod (Measure.infinitePi fun _ : ℕ => ν₀)) := by
  classical
  rw [iIndep_iff]
  intro s f hf
  -- Write each set as a preimage, using the whole space for the indices outside `s`.
  have hA : ∃ A : Set Ω, MeasurableSet A ∧ (none ∈ s → Prod.fst ⁻¹' A = f none) ∧
      (none ∉ s → A = Set.univ) := by
    by_cases h : none ∈ s
    · obtain ⟨A, hA, hA'⟩ := hf none h
      exact ⟨A, hA, fun _ => hA', fun h' => absurd h h'⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h' => absurd h' h, fun _ => rfl⟩
  have hB (i : ℕ) : ∃ B : Set β, MeasurableSet B ∧
      (some i ∈ s → (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B = f (some i)) := by
    by_cases h : some i ∈ s
    · obtain ⟨B, hB, hB'⟩ := hf (some i) h
      exact ⟨B, hB, fun _ => hB'⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h' => absurd h' h⟩
  obtain ⟨A, hAm, hAf, hAu⟩ := hA
  choose B hBm hBf using hB
  have hinter : ⋂ o ∈ s, f o =
      Prod.fst ⁻¹' A ∩ ⋂ i ∈ eraseNone s, (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B i := by
    ext p
    simp only [Set.mem_iInter, Set.mem_inter_iff, mem_eraseNone]
    constructor
    · intro hp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases h : none ∈ s
        · rw [hAf h]
          exact hp none h
        · simp [hAu h]
      · rw [hBf i hi]
        exact hp (some i) hi
    · rintro ⟨hpA, hpB⟩ o ho
      cases o with
      | none => rw [← hAf ho]; exact hpA
      | some i => rw [← hBf i ho]; exact hpB i ho
  -- Each coordinate of the second factor has law `ν₀`.
  have hlaw (i : ℕ) (hi : some i ∈ s) :
      μ.prod (Measure.infinitePi fun _ : ℕ => ν₀) (f (some i)) = ν₀ (B i) := by
    rw [← hBf i hi]
    exact ((measurePreserving_eval_infinitePi (fun _ => ν₀) i).comp
      measurePreserving_snd).measure_preimage (hBm i).nullMeasurableSet
  rw [hinter, prod_infinitePi_preimage_fst_inter_biInter ν₀ A hBm]
  by_cases h : none ∈ s
  · conv_rhs => rw [← insert_eq_of_mem h, ← insertNone_eraseNone, prod_insertNone]
    rw [← hAf h, measurePreserving_fst.measure_preimage hAm.nullMeasurableSet]
    exact congrArg _ (prod_congr rfl fun i hi => (hlaw i (mem_eraseNone.1 hi)).symm)
  · conv_rhs => rw [← erase_eq_of_notMem h, ← map_some_eraseNone, prod_map]
    rw [hAu h, measure_univ, one_mul]
    exact prod_congr rfl fun i hi => (hlaw i (mem_eraseNone.1 hi)).symm

end ProdInfinitePi

end TauCeti.Probability
