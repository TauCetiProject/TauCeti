/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
public import TauCeti.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Data.Finset.Sort
import TauCeti.MeasureTheory.Constructions.Polish.RealInjection
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono

/-!
# Standard Borel structure on finite configurations

Finite configurations with the final σ-algebra of the tuple maps form a standard Borel space
whenever the point space is standard Borel. An injective measurable map into the reals orders
the points, and each configuration has a unique increasing enumeration. The increasing tuples
form a measurable subset of the countable disjoint union of the finite powers of the point
space. `TauCeti.increasingTuplesMeasurableEquiv` identifies this subset with configurations.
The Borel ordering uses Mathlib's `MeasureTheory.embeddingReal`.

This structure makes finite configurations suitable as state spaces for regular conditional
laws and Markov kernels. Throughout, configurations carry `TauCeti.configMeasurableSpace`,
activated by the scope `TauCeti.FiniteConfiguration`, rather than the σ-algebra generated only
by individual membership tests.

On any measurable point space, a function of a parameter and a configuration is jointly measurable
exactly when it is jointly measurable in the parameter and the tuple on every tuple space
(`TauCeti.measurable_uncurry_iff_comp_toConfig`). For a fixed measurable set, its preimage on
each tuple space depends on the entries through only countably many measurable Boolean functions
on the point space. This reduces the claim to configurations in a standard Borel space.
-/

public section

open MeasureTheory Function Set
open scoped TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- The increasing tuples for a real-valued ordering form a measurable set. -/
theorem measurableSet_increasingTuples {f : S → ℝ} (hf : Measurable f) :
    MeasurableSet {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)} := by
  refine measurableSet_sigma_iff.mpr fun n => ?_
  exact (measurableSet_setOf_strictMono (ι := Fin n) (α := ℝ)).preimage
    (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i))

omit [MeasurableSpace S] in
/-- Increasing tuples parametrize each finite configuration exactly once. -/
private theorem bijective_increasingTupleToConfig {f : S → ℝ} (hf : Injective f) :
    Bijective (fun z : {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)} =>
      toConfig z.val.2) := by
  classical
  constructor
  · rintro ⟨⟨n, x⟩, hx⟩ ⟨⟨m, y⟩, hy⟩ hxy
    dsimp only at hx hy hxy
    have hn : n = m :=
      (card_toConfig_of_injective (x := x)
        (fun i j h => hx.injective (congrArg f h))).symm.trans
          ((congrArg Finset.card hxy).trans
            (card_toConfig_of_injective (x := y)
              (fun i j h => hy.injective (congrArg f h))))
    subst m
    have hr : Set.range (f ∘ x) = Set.range (f ∘ y) := by
      simp_rw [Set.range_comp, ← coe_toConfig, hxy]
    have he := (hx.range_inj_of_wellFoundedLT hy).mp hr
    have he' : x = y := funext fun i => hf (congr_fun he i)
    subst y
    rfl
  · intro s
    let : LinearOrder S := LinearOrder.lift' f hf
    refine ⟨⟨⟨s.card, s.orderEmbOfFin rfl⟩, ?_⟩, ?_⟩
    · -- The lifted order compares points by their images under `f`.
      exact fun i j hij => (s.orderEmbOfFin rfl).strictMono hij
    · simpa only [toConfig_def] using s.image_orderEmbOfFin_univ rfl

omit [MeasurableSpace S] in
/-- Every representation of a configuration can be selected from the entries of any tuple
representing it. This describes preimages of images of sets of increasing tuples using only
countably many coordinate selections. -/
private theorem preimage_image_increasingTupleToConfig (f : S → ℝ)
    (s : Set {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)}) (n : ℕ) :
    toConfig (n := n) ⁻¹'
        ((fun z : {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)} => toConfig z.val.2) '' s) =
      ⋃ k : ℕ, ⋃ a : Fin k → Fin n,
        {x | (⟨k, x ∘ a⟩ : Σ k : ℕ, Fin k → S) ∈ Subtype.val '' s} ∩
          {x | ∀ j, ∃ i, x (a i) = x j} := by
  classical
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨k, y⟩, hy⟩, hs, he⟩
    have h (i : Fin k) : ∃ j, x j = y i := by
      apply (mem_toConfig x _).mp
      rw [← he]
      exact (mem_toConfig y _).mpr ⟨i, rfl⟩
    choose a ha using h
    have hay : x ∘ a = y := funext ha
    refine ⟨k, a, ⟨⟨⟨k, y⟩, hy⟩, hs, by simp only [hay]⟩, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (mem_toConfig y _).mp (he ▸ (mem_toConfig x _).mpr ⟨j, rfl⟩)
    exact ⟨i, (ha i).trans hi⟩
  · rintro ⟨k, a, ⟨z, hs, hz⟩, ha⟩
    refine ⟨z, hs, ?_⟩
    have he : toConfig (x ∘ a) = toConfig x := by
      ext b
      simp only [mem_toConfig, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨a i, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ha j
    exact (congrArg (fun z : Σ k : ℕ, Fin k → S => toConfig z.2) hz).trans he

/-- The map from increasing tuples to their configurations is a measurable embedding. -/
private theorem measurableEmbedding_increasingTupleToConfig {f : S → ℝ}
    (hf : Measurable f) (hinj : Injective f) :
    MeasurableEmbedding (fun z : {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)} =>
      toConfig z.val.2) where
  injective := (bijective_increasingTupleToConfig hinj).injective
  measurable := by
    have hm : Measurable (fun z : Σ n : ℕ, Fin n → S => toConfig z.2) :=
      measurable_sigma_iff.mpr fun n => measurable_toConfig n
    exact hm.comp measurable_subtypeVal
  measurableSet_image' := by
    intro s hs
    have hs' := (MeasurableEmbedding.subtypeVal
      (measurableSet_increasingTuples hf)).measurableSet_image.mpr hs
    refine measurableSet_configMeasurableSpace_iff.mpr fun n => ?_
    rw [preimage_image_increasingTupleToConfig]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun a => ?_
    have hm : Measurable (fun x : Fin n → S => (⟨k, x ∘ a⟩ : Σ k : ℕ, Fin k → S)) :=
      (measurable_sigmaMk k).comp (Measurable.of_eval fun i => measurable_pi_apply (a i))
    refine (hs'.preimage hm).inter ?_
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun i =>
      by simpa only [Function.comp_apply, hinj.eq_iff] using
        measurableSet_eq_fun (hf.comp (measurable_pi_apply (a i)))
          (hf.comp (measurable_pi_apply j))

/-- Increasing tuples for an injective measurable real-valued map are measurably equivalent to
finite configurations. The forward map forgets the ordering of the tuple. -/
noncomputable def increasingTuplesMeasurableEquiv (f : S → ℝ) (hf : Measurable f)
    (hinj : Injective f) :
    {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)} ≃ᵐ Finset S where
  toEquiv := Equiv.ofBijective _ (bijective_increasingTupleToConfig hinj)
  measurable_toFun := (measurableEmbedding_increasingTupleToConfig hf hinj).measurable
  measurable_invFun := by
    intro s hs
    rw [← Equiv.image_eq_preimage_symm]
    exact (measurableEmbedding_increasingTupleToConfig hf hinj).measurableSet_image.mpr hs

/-- The increasing-tuple equivalence sends a tuple to its configuration. -/
@[simp] theorem increasingTuplesMeasurableEquiv_apply (f : S → ℝ) (hf : Measurable f)
    (hinj : Injective f) (z : {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)}) :
    increasingTuplesMeasurableEquiv f hf hinj z = toConfig z.val.2 :=
  (rfl)

/-- The inverse increasing-tuple equivalence enumerates exactly the points of the configuration. -/
@[simp] theorem range_increasingTuplesMeasurableEquiv_symm_apply (f : S → ℝ)
    (hf : Measurable f) (hinj : Injective f) (s : Finset S) :
    Set.range ((increasingTuplesMeasurableEquiv f hf hinj).symm s).val.2 = (s : Set S) := by
  simpa only [increasingTuplesMeasurableEquiv_apply, coe_toConfig] using
    congrArg (fun t : Finset S => (t : Set S))
      ((increasingTuplesMeasurableEquiv f hf hinj).apply_symm_apply s)

/-- Finite configurations with the final σ-algebra of the tuple maps are standard Borel
whenever the point space is standard Borel. -/
theorem standardBorelSpace_finset [StandardBorelSpace S] : StandardBorelSpace (Finset S) := by
  let f := embeddingReal S
  have hf : Measurable f := measurable_embeddingReal S
  have hinj : Injective f := (measurableEmbedding_embeddingReal S).injective
  have : StandardBorelSpace {z : Σ n : ℕ, Fin n → S | StrictMono (f ∘ z.2)} :=
    (measurableSet_increasingTuples hf).standardBorel
  exact (increasingTuplesMeasurableEquiv f hf hinj).symm.standardBorelSpace

scoped[TauCeti.FiniteConfiguration] attribute [instance] TauCeti.standardBorelSpace_finset

/-- **Joint measurability is tested on tuples.** A function of a parameter and a finite
configuration is jointly measurable exactly when it is jointly measurable in the parameter and the
tuple on every tuple space. No hypothesis on the point space is needed. -/
theorem measurable_uncurry_iff_comp_toConfig {T β : Type*} [MeasurableSpace T]
    [MeasurableSpace β] {g : T → Finset S → β} :
    Measurable (uncurry g) ↔
      ∀ n : ℕ, Measurable fun z : T × (Fin n → S) ↦ g z.1 (toConfig z.2) := by
  classical
  refine ⟨fun hg ↦ hg.comp_toConfig_snd, fun hg s hs ↦ ?_⟩
  -- on every tuple space the preimage of `s` is pulled back along a map `r` to a Polish space `R`
  choose q hq t ht hqt using fun n ↦ (hg n hs).exists_measurable_preimage_prodMap_comp
  let r : S → ℕ → ℕ → Bool := fun a n ↦ q n a
  have hr : Measurable r := Measurable.of_eval hq
  have hrt (n : ℕ) (a : T) (v : Fin n → S) :
      (a, fun i ↦ r (v i) n) ∈ t n ↔ g a (toConfig v) ∈ s :=
    Set.ext_iff.1 (hqt n) (a, v)
  -- enumerate the configurations of `R` in increasing order
  obtain ⟨f, hf, hfi, -⟩ := exists_measurable_injective_norm_le (ℕ → ℕ → Bool)
  let e : Finset (ℕ → ℕ → Bool) → Σ n : ℕ, Fin n → ℕ → ℕ → Bool := fun y ↦
    ((increasingTuplesMeasurableEquiv f hf hfi).symm y).val
  have he : Measurable e :=
    measurable_subtypeVal.comp (increasingTuplesMeasurableEquiv f hf hfi).symm.measurable
  have hrange (y : Finset (ℕ → ℕ → Bool)) : Set.range (e y).2 = y :=
    range_increasingTuplesMeasurableEquiv_symm_apply f hf hfi y
  have hD : Measurable fun p : T × (Σ n : ℕ, Fin n → ℕ → ℕ → Bool) ↦
      (p.1, fun i ↦ p.2.2 i p.2.1) ∈ t p.2.1 :=
    measurable_prod_sigma_iff.2 fun n ↦ measurableSet_setOfPred.1 ((ht n).preimage
      (measurable_fst.prodMk (Measurable.of_eval fun i ↦
        (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd))))
  convert measurableSet_setOfPred.2 (hD.comp (measurable_fst.prodMk
    (he.comp ((measurable_image_config hr).comp measurable_snd)))) using 1
  ext ⟨a, x⟩
  have hx (i) : ∃ b, r b = (e (x.image r)).2 i := by
    have h := Set.mem_range_self (f := (e (x.image r)).2) i
    rw [hrange, Finset.mem_coe, Finset.mem_image] at h
    exact h.imp fun _ hb ↦ hb.2
  choose v hrv using hx
  have himg : (toConfig v).image r = x.image r := by
    rw [← Finset.coe_inj, ← hrange (x.image r), Finset.coe_image, coe_toConfig, ← Set.range_comp]
    exact congrArg Set.range (funext hrv)
  obtain ⟨n, u, w, hu, hw, huw⟩ := exists_toConfig_eq_of_image_eq himg
  have hinv : g a (toConfig v) ∈ s ↔ g a x ∈ s := by
    rw [← hu, ← hw, ← hrt, ← hrt]
    exact iff_of_eq (congrArg (fun c ↦ (a, c) ∈ t n)
      (funext fun i ↦ congrFun (congrFun huw i) n))
  simp only [Set.mem_preimage, uncurry_apply_pair, Set.mem_ofPred_eq, comp_apply, ← hinv, ← hrt,
    hrv]

end TauCeti
