/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Order.Orthomodular.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Order.Bounds.Basic

/-!
# Probabilities and Borel measures on orthocomplemented posets

This module defines:

* `TauCeti.OrthomodularProbability L`: countably orthogonally additive probability functions
  `L → ℝ≥0∞` on an `OrthocomplementedPoset L`, together with complementation, finite additivity
  on orthogonal pairs, arbitrary convex mixtures (`TauCeti.OrthomodularProbability.mix`), Dirac
  probabilities on powersets (`TauCeti.OrthomodularProbability.dirac`), and separation from
  fullness (`TauCeti.OrthomodularProbability.eq_of_full`). Over a `SigmaOrthocomplementedPoset L`,
  this also yields monotonicity (`TauCeti.OrthomodularProbability.map_mono`) and orthogonality
  detection from full families (`TauCeti.OrthomodularProbability.add_le_one_of_isOrtho`,
  `TauCeti.OrthomodularProbability.isOrtho_iff_forall_add_le_one`).
* `TauCeti.OrthomodularBorelMeasure L`: normalized `L`-valued Borel measures on `ℝ` (defined on any
  `OrthocomplementedPoset L`), together with monotonicity, measurable pushforward (`map`),
  complementation (for `OrthomodularPoset L`), discrete measures built from countable pairwise
  orthogonal families with arbitrary real labels (`ofPairwiseOrtho`) and binary observables
  (`binary`, for `SigmaOrthocomplementedPoset L`), the indicator pushforward identity
  (`map_indicator_eq_binary`), binary characterization from `μ.apply {0, 1} h = ⊤`
  (`eq_binary_of_apply_pair_zero_one`), separation from separating families
  (`eq_of_forall_toMeasure_eq`, for `OrthocomplementedPoset L`), orthogonality from full families
  (`isOrtho_apply_of_add_le_one`, for `SigmaOrthocomplementedPoset L`), binary characterization
  for families that detect `⊤` (`eq_binary_of_pair_zero_one`, for `SigmaOrthomodularPoset L`),
  and the induced real Borel probability measure when paired with an `OrthomodularProbability`
  (`OrthomodularProbability.toMeasure`, for `OrthocomplementedPoset L`).

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A countably orthogonally additive probability on an orthocomplemented poset `L`, taking values
in `ℝ≥0∞` (automatically bounded by `1`). -/
structure OrthomodularProbability (L : Type*) [OrthocomplementedPoset L] where
  /-- The underlying probability assignment. -/
  toFun : L → ℝ≥0∞
  /-- The top element has probability `1`. -/
  map_top' : toFun ⊤ = 1
  /-- Countable additivity on pairwise orthogonal sequences with a least upper bound. -/
  hasSum_of_pairwise_isOrtho' :
    ∀ (q : ℕ → L), Pairwise (Function.onFun IsOrtho q) →
      ∀ s : L, IsLUB (Set.range q) s → HasSum (fun n ↦ toFun (q n)) (toFun s)

namespace OrthomodularProbability

section Orthocomplemented

variable {L : Type*} [OrthocomplementedPoset L]

instance : FunLike (OrthomodularProbability L) L ℝ≥0∞ where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {m₁ m₂ : OrthomodularProbability L} (h : ∀ a, m₁ a = m₂ a) : m₁ = m₂ :=
  DFunLike.ext m₁ m₂ h

@[simp]
theorem map_top (m : OrthomodularProbability L) : m ⊤ = 1 := m.map_top'

@[simp]
theorem map_bot (m : OrthomodularProbability L) : m ⊥ = 0 := by
  let q : ℕ → L := pairSeq ⊤ ⊥ ⊥
  have hlub : IsLUB (Set.range q) ⊤ := ⟨fun _ _ ↦ le_top, fun _ hu ↦ hu ⟨0, pairSeq_zero ⊤ ⊥ ⊥⟩⟩
  have hsum : ∑' n, m (q n) = 1 :=
    (m.hasSum_of_pairwise_isOrtho' q (pairwise_isOrtho_pairSeq_bot (isOrtho_bot ⊤)) ⊤ hlub)
      |>.tsum_eq.trans m.map_top
  have hle : 1 + m ⊥ ≤ 1 := by
    have h := sum_le_tsum ({0, 1} : Finset ℕ) (f := fun n ↦ m (q n))
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hsum] at h
    simpa [q, m.map_top] using h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1
    (by simpa only [add_zero] using le_antisymm hle le_self_add)

theorem hasSum_of_pairwise_isOrtho (m : OrthomodularProbability L) {ι : Type*} [Countable ι]
    {q : ι → L} (hq : Pairwise (Function.onFun IsOrtho q)) {s : L} (hs : IsLUB (Set.range q) s) :
    HasSum (fun i ↦ m (q i)) (m s) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hsum := m.hasSum_of_pairwise_isOrtho' (Function.extend e q fun _ ↦ ⊥)
    (pairwise_isOrtho_extend_bot e hq) s ((isLUB_range_extend_bot_iff (he.factorsThrough q)).2 hs)
  have hfun : (fun n ↦ m (Function.extend e q (fun _ ↦ ⊥) n)) =
      Function.extend e (fun i ↦ m (q i)) 0 := by
    funext n
    simpa [Function.comp_def, Pi.zero_def] using Function.apply_extend m e (fun _ ↦ ⊥) n
  change HasSum (fun n ↦ m (Function.extend e q (fun _ ↦ ⊥) n)) (m s) at hsum
  rwa [hfun, hasSum_extend_zero he] at hsum

theorem tsum_of_pairwise_isOrtho (m : OrthomodularProbability L) {ι : Type*} [Countable ι]
    {q : ι → L} (hq : Pairwise (Function.onFun IsOrtho q)) {s : L} (hs : IsLUB (Set.range q) s) :
    ∑' i, m (q i) = m s :=
  (m.hasSum_of_pairwise_isOrtho hq hs).tsum_eq

/-- Finite additivity of an orthomodular probability on an orthogonal pair. -/
theorem map_eq_add_of_isOrtho (m : OrthomodularProbability L) {a b c : L}
    (hab : IsOrtho a b) (hc : IsLUB {a, b} c) : m c = m a + m b := by
  have h := m.tsum_of_pairwise_isOrtho (q := fun i : Bool ↦ cond i b a)
    (pairwise_on_bool.2 hab.symm)
    (by simpa only [Bool.range_eq, Bool.cond_false, Bool.cond_true] using hc)
  simpa only [tsum_bool, Bool.cond_false, Bool.cond_true] using h.symm

theorem map_add_compl (m : OrthomodularProbability L) (a : L) : m a + m aᶜ = 1 := by
  simpa [m.map_top] using (m.map_eq_add_of_isOrtho (isOrtho_compl_right a)
    (OrthocomplementedPoset.isLUB_pair_compl a)).symm

theorem map_le_one (m : OrthomodularProbability L) (a : L) : m a ≤ 1 :=
  le_self_add.trans (m.map_add_compl a).le

@[simp]
theorem map_ne_top (m : OrthomodularProbability L) (a : L) : m a ≠ ∞ :=
  ((m.map_le_one a).trans_lt ENNReal.one_lt_top).ne

theorem map_compl (m : OrthomodularProbability L) (a : L) : m aᶜ = 1 - m a := by
  have h := m.map_add_compl a
  rw [← h, ENNReal.add_sub_cancel_left (m.map_ne_top a)]

/-- Convex mixture of probabilities on an orthocomplemented poset indexed by an arbitrary type
`ι`. -/
noncomputable def mix {ι : Type*} (m : ι → OrthomodularProbability L) (t : ι → ℝ≥0∞)
    (ht : ∑' i, t i = 1) : OrthomodularProbability L where
  toFun a := ∑' i, t i * m i a
  map_top' := by simpa using ht
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    calc ∑' n, ∑' i, t i * m i (q n)
        = ∑' i, ∑' n, t i * m i (q n) := tsum_comm
      _ = ∑' i, t i * ∑' n, m i (q n) := by simp_rw [ENNReal.tsum_mul_left]
      _ = ∑' i, t i * m i s := by simp_rw [(m _).tsum_of_pairwise_isOrtho hq hs]

@[simp]
theorem mix_apply {ι : Type*} (m : ι → OrthomodularProbability L) (t : ι → ℝ≥0∞)
    (ht : ∑' i, t i = 1) (a : L) :
    mix m t ht a = ∑' i, t i * m i a :=
  (rfl)

/-- The Dirac probability at `x : α` on the powerset σ-orthomodular poset `Set α`. -/
noncomputable def dirac {α : Type*} (x : α) : OrthomodularProbability (Set α) where
  toFun s :=
    letI : MeasurableSpace α := ⊤
    Measure.dirac x s
  map_top' := by
    let : MeasurableSpace α := ⊤
    exact measure_univ
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    let : MeasurableSpace α := ⊤
    have hseq : s = ⋃ n, q n := hs.unique isLUB_iSup
    rw [hseq]
    have hdisj : Pairwise (Function.onFun Disjoint q) := fun _ _ hij ↦
      Set.subset_compl_iff_disjoint_right.1 (isOrtho_def.1 (hq hij))
    exact CompleteLattice.summable.hasSum_iff.2
      (measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete).symm

@[simp]
theorem dirac_apply {α : Type*} (x : α) (s : Set α) :
    dirac x s = s.indicator 1 x := by
  let : MeasurableSpace α := ⊤
  exact Measure.dirac_apply' x MeasurableSet.of_discrete

/-- The Dirac probabilities on `Set α` form a full family. -/
theorem le_of_forall_dirac_le {α : Type*} {a b : Set α}
    (h : ∀ x : α, dirac x a ≤ dirac x b) : a ≤ b := fun x hx ↦ by
  have hle := h x
  simp only [dirac_apply, Set.indicator_of_mem hx, Pi.one_apply] at hle
  by_contra hxb
  simp [Set.indicator_of_notMem hxb] at hle

/-- A full family of orthomodular probabilities separates elements of `L`. -/
theorem eq_of_full {J : Set (OrthomodularProbability L)}
    (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    {a b : L} (h : ∀ m ∈ J, m a = m b) : a = b :=
  le_antisymm (hfull _ _ fun m hm ↦ (h m hm).le) (hfull _ _ fun m hm ↦ (h m hm).ge)

end Orthocomplemented

section SigmaOrthocomplemented

variable {L : Type*} [SigmaOrthocomplementedPoset L]

/-- Every orthomodular probability assigns sum at most `1` to an orthogonal pair. -/
theorem add_le_one_of_isOrtho (m : OrthomodularProbability L) {a b : L} (hab : IsOrtho a b) :
    m a + m b ≤ 1 := by
  have hlub : IsLUB {a, b}
      (orthoSup (fun i : Bool ↦ cond i b a) (pairwise_on_bool.2 hab.symm)) := by
    simpa only [Bool.range_eq, Bool.cond_false, Bool.cond_true] using
      isLUB_orthoSup (fun i : Bool ↦ cond i b a) (pairwise_on_bool.2 hab.symm)
  rw [← m.map_eq_add_of_isOrtho hab hlub]
  exact m.map_le_one _

theorem map_mono (m : OrthomodularProbability L) {a b : L} (hab : a ≤ b) : m a ≤ m b := by
  have hortho : IsOrtho a bᶜ :=
    isOrtho_def.2 (by simpa only [OrthocomplementedPoset.compl_compl] using hab)
  have h := m.add_le_one_of_isOrtho hortho
  rw [← m.map_add_compl b] at h
  exact (ENNReal.add_le_add_iff_right (m.map_ne_top bᶜ)).1 h

/-- With respect to a full family of probabilities, two elements of `L` are orthogonal if and only
if every member of the family assigns them sum at most `1`. -/
theorem isOrtho_iff_forall_add_le_one {J : Set (OrthomodularProbability L)}
    (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b) {a b : L} :
    IsOrtho a b ↔ ∀ m ∈ J, m a + m b ≤ 1 := by
  refine ⟨fun hab m _ ↦ m.add_le_one_of_isOrtho hab, fun hsum ↦ ?_⟩
  rw [isOrtho_def]
  refine hfull _ _ fun m hm ↦ ?_
  rw [m.map_compl]
  exact (ENNReal.le_sub_iff_add_le_right (m.map_ne_top b) (m.map_le_one b)).2 (hsum m hm)

end SigmaOrthocomplemented

end OrthomodularProbability

/-- A normalized Borel measure on `ℝ` taking values in an orthocomplemented poset `L`. It stores
values only on measurable sets so equality is extensional on the measurable sets. -/
structure OrthomodularBorelMeasure (L : Type*) [OrthocomplementedPoset L] where
  /-- Evaluate the measure on a measurable subset of `ℝ`. -/
  apply : ∀ E : Set ℝ, MeasurableSet E → L
  /-- The whole line maps to `⊤`. -/
  apply_univ : apply Set.univ MeasurableSet.univ = ⊤
  /-- Disjoint measurable sets map to orthogonal elements. -/
  isOrtho_of_disjoint :
    ∀ {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F),
      Disjoint E F → IsOrtho (apply E hE) (apply F hF)
  /-- Countable disjoint unions map to least upper bounds. -/
  isLUB_iUnion_of_disjoint :
    ∀ (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n)),
      Pairwise (Function.onFun Disjoint E) →
        IsLUB (Set.range fun n ↦ apply (E n) (hE n))
          (apply (⋃ n, E n) (MeasurableSet.iUnion hE))

attribute [simp] OrthomodularBorelMeasure.apply_univ

namespace OrthomodularBorelMeasure

section Orthocomplemented

variable {L : Type*} [OrthocomplementedPoset L]

@[ext]
theorem ext {μ ν : OrthomodularBorelMeasure L}
    (h : ∀ E hE, μ.apply E hE = ν.apply E hE) : μ = ν := by
  cases μ
  cases ν
  congr
  funext E hE
  exact h E hE

@[simp]
theorem apply_empty (μ : OrthomodularBorelMeasure L) :
    μ.apply ∅ MeasurableSet.empty = ⊥ :=
  isOrtho_self_iff.1 (μ.isOrtho_of_disjoint MeasurableSet.empty MeasurableSet.empty
    (disjoint_empty ∅))

theorem apply_congr (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E = F) :
    μ.apply E hE = μ.apply F hF := by
  subst h
  rfl

theorem apply_mono (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : E ⊆ F) :
    μ.apply E hE ≤ μ.apply F hF := by
  let S : ℕ → Set ℝ := pairSeq E (F \ E) ∅
  have hS : ∀ n, MeasurableSet (S n) := forall_pairSeq_iff.2 ⟨hE, hF.diff hE, MeasurableSet.empty⟩
  have hSd : Pairwise (Function.onFun Disjoint S) :=
    pairwise_pairSeq (fun h ↦ h.symm) disjoint_sdiff_self_right (disjoint_empty _)
      (disjoint_empty _) (disjoint_empty _)
  have hunion : (⋃ n, S n) = F := by
    rw [← Set.sUnion_range, range_pairSeq]
    ext x
    simp [union_sdiff_cancel hEF]
  have h := (μ.isLUB_iUnion_of_disjoint S hS hSd).1 ⟨0, rfl⟩
  dsimp only at h
  rw [μ.apply_congr (hS 0) hE (pairSeq_zero _ _ _),
    μ.apply_congr (MeasurableSet.iUnion hS) hF hunion] at h
  exact h

/-- Any countable union of measurable sets maps to the least upper bound of their values. -/
theorem isLUB_iUnion (μ : OrthomodularBorelMeasure L) {ι : Type*} [Countable ι]
    (E : ι → Set ℝ) (hE : ∀ i, MeasurableSet (E i)) :
    IsLUB (Set.range fun i ↦ μ.apply (E i) (hE i))
      (μ.apply (⋃ i, E i) (MeasurableSet.iUnion hE)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [μ.apply_congr (MeasurableSet.iUnion hE) MeasurableSet.empty (iUnion_of_empty E),
      μ.apply_empty]
    exact ⟨by rintro _ ⟨i, _⟩; exact isEmptyElim i, fun _ _ ↦ bot_le⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    refine ⟨by rintro _ ⟨i, rfl⟩; exact μ.apply_mono (hE i) _ (subset_iUnion E i), fun u hu ↦ ?_⟩
    have hdisj_lub := μ.isLUB_iUnion_of_disjoint (disjointed (E ∘ f))
      (MeasurableSet.disjointed fun n ↦ hE (f n)) (disjoint_disjointed (E ∘ f))
    have hunion : (⋃ n, disjointed (E ∘ f) n) = ⋃ i, E i :=
      iUnion_disjointed.trans (hf.iUnion_comp E)
    rw [μ.apply_congr _ (MeasurableSet.iUnion hE) hunion] at hdisj_lub
    exact hdisj_lub.2 fun _ ⟨n, hn⟩ ↦
      hn ▸ (μ.apply_mono _ (hE (f n)) (disjointed_subset (E ∘ f) n)).trans (hu ⟨f n, rfl⟩)

/-- The union of two measurable sets maps to the least upper bound of their values. -/
theorem isLUB_union (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    IsLUB {μ.apply E hE, μ.apply F hF} (μ.apply (E ∪ F) (hE.union hF)) := by
  have hS : ∀ b : Bool, MeasurableSet (cond b E F) := fun b ↦ by cases b <;> assumption
  have h := μ.isLUB_iUnion (fun b : Bool ↦ cond b E F) hS
  rw [Bool.range_eq, Set.pair_comm,
    μ.apply_congr (MeasurableSet.iUnion hS) (hE.union hF) Set.union_eq_iUnion.symm] at h
  exact h

/-- Pushforward of an `L`-valued Borel measure along a measurable map `f : ℝ → ℝ`. -/
def map (μ : OrthomodularBorelMeasure L) (f : ℝ → ℝ) (hf : Measurable f) :
    OrthomodularBorelMeasure L where
  apply E hE := μ.apply (f ⁻¹' E) (hf hE)
  apply_univ := μ.apply_congr (hf MeasurableSet.univ) MeasurableSet.univ preimage_univ
    |>.trans μ.apply_univ
  isOrtho_of_disjoint hE hF hEF :=
    μ.isOrtho_of_disjoint (hf hE) (hf hF) (hEF.preimage f)
  isLUB_iUnion_of_disjoint E hE hdisj := by
    have h := μ.isLUB_iUnion_of_disjoint (fun n ↦ f ⁻¹' E n) (fun n ↦ hf (hE n))
      (fun i j hij ↦ (hdisj hij).preimage f)
    rwa [μ.apply_congr (MeasurableSet.iUnion fun n ↦ hf (hE n)) (hf (MeasurableSet.iUnion hE))
      (preimage_iUnion).symm] at h

@[simp]
theorem map_apply (μ : OrthomodularBorelMeasure L) (f : ℝ → ℝ) (hf : Measurable f)
    (E : Set ℝ) (hE : MeasurableSet E) :
    (μ.map f hf).apply E hE = μ.apply (f ⁻¹' E) (hf hE) :=
  (rfl)

@[simp]
theorem map_id (μ : OrthomodularBorelMeasure L) : μ.map id measurable_id = μ := by
  ext E hE
  exact μ.apply_congr _ hE preimage_id

theorem map_comp (μ : OrthomodularBorelMeasure L) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    μ.map (g ∘ f) (hg.comp hf) = (μ.map f hf).map g hg := by
  ext E hE
  exact μ.apply_congr _ _ preimage_comp

end Orthocomplemented

section SigmaOrthocomplemented

variable {L : Type*} [SigmaOrthocomplementedPoset L]

/-- Build a discrete `L`-valued Borel measure from a countable pairwise orthogonal family `r`
labeled by real outcomes `x : ι → ℝ` whose least upper bound is `⊤`. -/
noncomputable def ofPairwiseOrtho {ι : Type*} [Countable ι] (x : ι → ℝ) (r : ι → L)
    (hr : Pairwise (Function.onFun IsOrtho r)) (htop : IsLUB (Set.range r) ⊤) :
    OrthomodularBorelMeasure L where
  apply E _ := subjoin r hr (x ⁻¹' E)
  apply_univ := (isLUB_subjoin_univ r hr).unique htop
  isOrtho_of_disjoint _ _ hEF :=
    isOrtho_subjoin_of_disjoint r hr (hEF.preimage x)
  isLUB_iUnion_of_disjoint E _ _ := by
    rw [Set.preimage_iUnion]
    exact isLUB_subjoin_iUnion r hr fun n ↦ x ⁻¹' E n

theorem ofPairwiseOrtho_apply {ι : Type*} [Countable ι] (x : ι → ℝ) (r : ι → L)
    (hr : Pairwise (Function.onFun IsOrtho r)) (htop : IsLUB (Set.range r) ⊤)
    (E : Set ℝ) (hE : MeasurableSet E) :
    (ofPairwiseOrtho x r hr htop).apply E hE = subjoin r hr (x ⁻¹' E) :=
  (rfl)

@[simp]
theorem ofPairwiseOrtho_apply_singleton {ι : Type*} [Countable ι] {x : ι → ℝ}
    (hx : Function.Injective x) (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (htop : IsLUB (Set.range r) ⊤) (i : ι) :
    (ofPairwiseOrtho x r hr htop).apply {x i} (measurableSet_singleton _) = r i := by
  rw [ofPairwiseOrtho_apply, ← Set.image_singleton (f := x),
    Set.preimage_image_eq {i} hx, subjoin_singleton]

theorem exists_ofPairwiseOrtho_apply_range_succ_eq (q : ℕ → L)
    (hq : Pairwise (Function.onFun IsOrtho q)) {s : L} (hs : IsLUB (Set.range q) s) :
    let r : ℕ → L := fun k ↦ match k with | 0 => sᶜ | n + 1 => q n
    ∃ (hr : Pairwise (Function.onFun IsOrtho r)) (htop : IsLUB (Set.range r) ⊤),
      (ofPairwiseOrtho (Nat.cast : ℕ → ℝ) r hr htop).apply
        (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
        (Set.countable_range _).measurableSet = s := by
  intro r
  have hr : Pairwise (Function.onFun IsOrtho r) :=
    pairwise_isOrtho_cons_compl q hq fun n ↦ hs.1 ⟨n, rfl⟩
  have htop : IsLUB (Set.range r) ⊤ := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    have hsu : s ≤ u := hs.2 fun _ ⟨n, hn⟩ ↦ hn ▸ hu ⟨n + 1, rfl⟩
    exact (OrthocomplementedPoset.isLUB_pair_compl s).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hsu
      · exact hu ⟨0, rfl⟩
  refine ⟨hr, htop, ?_⟩
  have hset : (Nat.cast : ℕ → ℝ) ⁻¹' (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) =
      Set.range Nat.succ := by
    rw [Set.range_comp' (Nat.cast : ℕ → ℝ) Nat.succ, Set.preimage_image_eq _ Nat.cast_injective]
  rw [ofPairwiseOrtho_apply, hset]
  exact (isLUB_subjoin r hr (Set.range Nat.succ)).unique (by
    rw [← Set.range_comp]
    exact hs)

/-- The binary `L`-valued Borel measure supported on `{0, 1}` corresponding to `a : L`. -/
noncomputable def binary (a : L) : OrthomodularBorelMeasure L :=
  ofPairwiseOrtho (fun b : Bool ↦ cond b (1 : ℝ) 0) (fun b : Bool ↦ cond b a aᶜ)
    (pairwise_on_bool.2 (isOrtho_compl_right a))
    (by
      simpa only [Bool.range_eq, Bool.cond_false, Bool.cond_true, Set.pair_comm] using
        OrthocomplementedPoset.isLUB_pair_compl a)

theorem binary_apply_le_iff (a : L) {E : Set ℝ} (hE : MeasurableSet E) {u : L} :
    (binary a).apply E hE ≤ u ↔ ((0 : ℝ) ∈ E → aᶜ ≤ u) ∧ ((1 : ℝ) ∈ E → a ≤ u) := by
  unfold binary
  simp [ofPairwiseOrtho_apply, subjoin_le_iff, Bool.forall_bool]

@[simp]
theorem binary_apply_singleton_one (a : L) :
    (binary a).apply {1} (measurableSet_singleton 1) = a :=
  eq_of_forall_ge_iff fun u ↦ by simp [binary_apply_le_iff]

@[simp]
theorem binary_apply_singleton_zero (a : L) :
    (binary a).apply {0} (measurableSet_singleton 0) = aᶜ :=
  eq_of_forall_ge_iff fun u ↦ by simp [binary_apply_le_iff]

theorem binary_apply_of_mem_of_mem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∈ E) (h0 : (0 : ℝ) ∈ E) : (binary a).apply E hE = ⊤ := by
  refine top_le_iff.1 ((OrthocomplementedPoset.isLUB_pair_compl a).2 ?_)
  rintro x (hx | hx)
  · rw [hx]; simpa using (binary a).apply_mono (measurableSet_singleton 1) hE (by simpa using h1)
  · rw [hx]; simpa using (binary a).apply_mono (measurableSet_singleton 0) hE (by simpa using h0)

@[simp]
theorem binary_apply_pair_zero_one (a : L) :
    (binary a).apply {0, 1}
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)) = ⊤ :=
  binary_apply_of_mem_of_mem a _ (by simp) (by simp)

theorem binary_apply_of_mem_of_notMem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∈ E) (h0 : (0 : ℝ) ∉ E) : (binary a).apply E hE = a :=
  le_antisymm
    ((binary_apply_le_iff a hE).2 ⟨fun h ↦ absurd h h0, fun _ ↦ le_rfl⟩)
    (by simpa using (binary a).apply_mono (measurableSet_singleton 1) hE (by simpa using h1))

theorem binary_apply_of_notMem_of_mem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∉ E) (h0 : (0 : ℝ) ∈ E) : (binary a).apply E hE = aᶜ :=
  le_antisymm
    ((binary_apply_le_iff a hE).2 ⟨fun _ ↦ le_rfl, fun h ↦ absurd h h1⟩)
    (by simpa using (binary a).apply_mono (measurableSet_singleton 0) hE (by simpa using h0))

theorem binary_apply_of_notMem_of_notMem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∉ E) (h0 : (0 : ℝ) ∉ E) : (binary a).apply E hE = ⊥ :=
  le_bot_iff.1 ((binary_apply_le_iff a hE).2 ⟨fun h ↦ absurd h h0, fun h ↦ absurd h h1⟩)

end SigmaOrthocomplemented

section Orthomodular

variable {L : Type*} [OrthomodularPoset L]

@[simp]
theorem apply_compl (μ : OrthomodularBorelMeasure L) {E : Set ℝ} (hE : MeasurableSet E) :
    μ.apply Eᶜ hE.compl = (μ.apply E hE)ᶜ := by
  have hortho := μ.isOrtho_of_disjoint hE hE.compl disjoint_compl_right
  have hlub : IsLUB {μ.apply E hE, μ.apply Eᶜ hE.compl} ⊤ := by
    have h := μ.isLUB_union hE hE.compl
    rwa [μ.apply_congr (hE.union hE.compl) MeasurableSet.univ (union_compl_self E),
      μ.apply_univ] at h
  have hglb := isGLB_compl_of_isOrtho_of_isLUB hortho hlub
  have htop_glb : IsGLB {⊤, (μ.apply E hE)ᶜ} (μ.apply E hE)ᶜ :=
    ⟨by rintro _ (rfl | rfl) <;> simp, fun _ hu ↦ hu (by simp)⟩
  exact hglb.unique htop_glb

end Orthomodular

section SigmaOrthomodular

variable {L : Type*} [SigmaOrthomodularPoset L]

/-- Pushing any `L`-valued Borel measure forward along the indicator of a measurable set `E`
yields the binary measure associated to `μ.apply E hE`. -/
theorem map_indicator_eq_binary (μ : OrthomodularBorelMeasure L) {E : Set ℝ}
    (hE : MeasurableSet E) :
    μ.map (E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE) =
      binary (μ.apply E hE) := by
  classical
  ext F hF
  rw [map_apply]
  have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' F =
      (if (1 : ℝ) ∈ F then E else ∅) ∪ if (0 : ℝ) ∈ F then Eᶜ else ∅ :=
    Set.indicator_const_preimage_eq_union E F (1 : ℝ)
  by_cases h1F : (1 : ℝ) ∈ F <;> by_cases h0F : (0 : ℝ) ∈ F
  · rw [binary_apply_of_mem_of_mem _ hF h1F h0F]
    exact (μ.apply_congr _ MeasurableSet.univ (by simp [hpre, h1F, h0F])).trans μ.apply_univ
  · rw [binary_apply_of_mem_of_notMem _ hF h1F h0F]
    exact μ.apply_congr _ hE (by simp [hpre, h1F, h0F])
  · rw [binary_apply_of_notMem_of_mem _ hF h1F h0F]
    exact (μ.apply_congr _ hE.compl (by simp [hpre, h1F, h0F])).trans (μ.apply_compl hE)
  · rw [binary_apply_of_notMem_of_notMem _ hF h1F h0F]
    exact (μ.apply_congr _ MeasurableSet.empty (by simp [hpre, h1F, h0F])).trans μ.apply_empty

/-- An `L`-valued Borel measure assigning `⊤` to `{0, 1}` equals the binary measure of its
value at `{1}`. -/
theorem eq_binary_of_apply_pair_zero_one (μ : OrthomodularBorelMeasure L)
    {h01 : MeasurableSet ({0, 1} : Set ℝ)} (hμ : μ.apply {0, 1} h01 = ⊤) :
    μ = binary (μ.apply {1} (measurableSet_singleton 1)) := by
  have hcompl : μ.apply ({0, 1} : Set ℝ)ᶜ h01.compl = ⊥ := by
    rw [μ.apply_compl h01, hμ, compl_top_eq]
  have hinter (F : Set ℝ) (hF : MeasurableSet F) :
      μ.apply F hF = μ.apply (F ∩ {0, 1}) (hF.inter h01) := by
    have hbot : μ.apply (F ∩ ({0, 1} : Set ℝ)ᶜ) (hF.inter h01.compl) = ⊥ :=
      le_bot_iff.1 ((μ.apply_mono (hF.inter h01.compl) h01.compl inter_subset_right).trans
        hcompl.le)
    have hlub := μ.isLUB_union (hF.inter h01) (hF.inter h01.compl)
    rw [μ.apply_congr _ hF (inter_union_compl F {0, 1}), hbot] at hlub
    exact hlub.unique ⟨by rintro _ (rfl | rfl) <;> simp, fun _ hu ↦ hu (by simp)⟩
  have heqOn : Set.EqOn (({1} : Set ℝ).indicator fun _ ↦ (1 : ℝ)) id {0, 1} := by
    rintro x (rfl | rfl) <;> simp
  rw [← μ.map_indicator_eq_binary (measurableSet_singleton 1)]
  ext F hF
  rw [map_apply, hinter F hF,
    hinter _ (measurable_const.indicator (measurableSet_singleton 1) hF)]
  refine μ.apply_congr _ _ ?_
  simpa only [Set.inter_comm, Set.preimage_id] using (heqOn.inter_preimage_eq F).symm

end SigmaOrthomodular

end OrthomodularBorelMeasure

namespace OrthomodularProbability

section Orthocomplemented

variable {L : Type*} [OrthocomplementedPoset L]

/-- Pair a probability `m` on `L` with an `L`-valued Borel measure `μ` to obtain a real Borel
probability measure. -/
noncomputable def toMeasure (m : OrthomodularProbability L) (μ : OrthomodularBorelMeasure L) :
    Measure ℝ :=
  Measure.ofMeasurable (fun E hE ↦ m (μ.apply E hE)) (by simp)
    (fun E hE hdisj ↦ by
      have hortho : Pairwise (Function.onFun IsOrtho fun n ↦ μ.apply (E n) (hE n)) :=
        fun _ _ hij ↦ μ.isOrtho_of_disjoint (hE _) (hE _) (hdisj hij)
      exact (m.tsum_of_pairwise_isOrtho hortho (μ.isLUB_iUnion_of_disjoint E hE hdisj)).symm)

@[simp]
theorem toMeasure_apply (m : OrthomodularProbability L) (μ : OrthomodularBorelMeasure L)
    {E : Set ℝ} (hE : MeasurableSet E) :
    m.toMeasure μ E = m (μ.apply E hE) :=
  Measure.ofMeasurable_apply E hE

instance isProbabilityMeasure_toMeasure (m : OrthomodularProbability L)
    (μ : OrthomodularBorelMeasure L) : IsProbabilityMeasure (m.toMeasure μ) :=
  ⟨by rw [toMeasure_apply m μ MeasurableSet.univ, μ.apply_univ, m.map_top]⟩

theorem toMeasure_map (m : OrthomodularProbability L) (μ : OrthomodularBorelMeasure L)
    (f : ℝ → ℝ) (hf : Measurable f) :
    m.toMeasure (μ.map f hf) = (m.toMeasure μ).map f := by
  ext E hE
  rw [toMeasure_apply m _ hE, OrthomodularBorelMeasure.map_apply,
    Measure.map_apply hf hE, toMeasure_apply m _ (hf hE)]

theorem toMeasure_mix {ι : Type*} (m : ι → OrthomodularProbability L) (t : ι → ℝ≥0∞)
    (ht : ∑' i, t i = 1) (μ : OrthomodularBorelMeasure L) :
    (mix m t ht).toMeasure μ = Measure.sum fun i ↦ t i • (m i).toMeasure μ := by
  ext E hE
  rw [toMeasure_apply _ μ hE, mix_apply, Measure.sum_apply _ hE]
  simp_rw [_root_.smul_apply, smul_eq_mul, toMeasure_apply _ μ hE]

end Orthocomplemented

section SigmaOrthocomplemented

variable {L : Type*} [SigmaOrthocomplementedPoset L]

theorem toMeasure_binary_pair_zero_one (m : OrthomodularProbability L) (a : L) :
    m.toMeasure (OrthomodularBorelMeasure.binary a) {0, 1} = 1 := by
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rw [toMeasure_apply m _ hm, OrthomodularBorelMeasure.binary_apply_pair_zero_one, m.map_top]

theorem toMeasure_binary_singleton_one (m : OrthomodularProbability L) (a : L) :
    m.toMeasure (OrthomodularBorelMeasure.binary a) {1} = m a := by
  rw [toMeasure_apply m _ (measurableSet_singleton 1),
    OrthomodularBorelMeasure.binary_apply_singleton_one]

end SigmaOrthocomplemented

end OrthomodularProbability

namespace OrthomodularBorelMeasure

section Orthocomplemented

variable {L : Type*} [OrthocomplementedPoset L]

/-- Two `L`-valued Borel measures are equal if they induce the same real Borel probability
measure under every member of a separating family of probabilities on `L`. -/
theorem eq_of_forall_toMeasure_eq {J : Set (OrthomodularProbability L)}
    (hsep : ∀ a b : L, (∀ m ∈ J, m a = m b) → a = b)
    {μ ν : OrthomodularBorelMeasure L}
    (h : ∀ m ∈ J, m.toMeasure μ = m.toMeasure ν) : μ = ν := by
  ext E hE
  exact hsep _ _ fun m hm ↦ by
    simpa only [m.toMeasure_apply _ hE] using congrArg (fun ρ : Measure ℝ ↦ ρ E) (h m hm)

end Orthocomplemented

section SigmaOrthocomplemented

variable {L : Type*} [SigmaOrthocomplementedPoset L]

/-- If a full family of probabilities assigns sum at most `1` to `μ` on `E` and `ν` on `F`,
then `μ.apply E hE` and `ν.apply F hF` are orthogonal. -/
theorem isOrtho_apply_of_add_le_one {J : Set (OrthomodularProbability L)}
    (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    {μ ν : OrthomodularBorelMeasure L} {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hsum : ∀ m ∈ J, m.toMeasure μ E + m.toMeasure ν F ≤ 1) :
    IsOrtho (μ.apply E hE) (ν.apply F hF) :=
  (OrthomodularProbability.isOrtho_iff_forall_add_le_one hfull).2 fun m hm ↦ by
    simpa only [m.toMeasure_apply _ hE, m.toMeasure_apply _ hF] using hsum m hm

end SigmaOrthocomplemented

section SigmaOrthomodular

variable {L : Type*} [SigmaOrthomodularPoset L]

/-- An `L`-valued Borel measure whose induced real laws under a family of probabilities that
detects `⊤` are all supported on `{0, 1}` equals the binary measure of its value at `{1}`. -/
theorem eq_binary_of_pair_zero_one {J : Set (OrthomodularProbability L)}
    (htop : ∀ a : L, (∀ m ∈ J, m a = 1) → a = ⊤)
    (μ : OrthomodularBorelMeasure L)
    (hμ : ∀ m ∈ J, m.toMeasure μ {0, 1} = 1) :
    μ = binary (μ.apply {1} (measurableSet_singleton 1)) := by
  have hm01 : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  refine μ.eq_binary_of_apply_pair_zero_one (h01 := hm01) (htop _ fun m hm ↦ ?_)
  rw [← m.toMeasure_apply μ hm01, hμ m hm]

end SigmaOrthomodular

end OrthomodularBorelMeasure

end TauCeti
