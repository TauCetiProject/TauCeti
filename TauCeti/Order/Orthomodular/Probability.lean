/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Order.Orthomodular.Basic

/-!
# Probabilities and Borel measures on σ-orthomodular posets

On a σ-orthomodular poset `L`, this module defines:

* `TauCeti.OrthomodularProbability L`: countably orthogonally additive probability functions
  `L → ℝ≥0∞`, together with monotonicity, complementation, finite additivity on orthogonal pairs,
  and countable convex mixtures (`TauCeti.OrthomodularProbability.mix`).
* `TauCeti.OrthomodularBorelMeasure L`: normalized `L`-valued Borel measures on `ℝ`, together
  with complementation, monotonicity, measurable pushforward (`map`), binary observables
  (`binary`), discrete `ℕ`-supported measures built from pairwise orthogonal sequences
  (`ofPairwiseOrtho`), and the induced real Borel probability measure when paired with an
  `OrthomodularProbability` (`OrthomodularProbability.toMeasure`).

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A countably orthogonally additive probability on a σ-orthomodular poset `L`, taking values
in `ℝ≥0∞` (automatically bounded by `1`). -/
structure OrthomodularProbability (L : Type*) [SigmaOrthomodularPoset L] where
  /-- The underlying probability assignment. -/
  toFun : L → ℝ≥0∞
  /-- The bottom element has probability `0`. -/
  map_bot' : toFun ⊥ = 0
  /-- The top element has probability `1`. -/
  map_top' : toFun ⊤ = 1
  /-- Countable additivity on pairwise orthogonal sequences with a least upper bound. -/
  hasSum_of_pairwise_isOrtho' :
    ∀ (q : ℕ → L), Pairwise (Function.onFun IsOrtho q) →
      ∀ s : L, IsLUB (Set.range q) s → HasSum (fun n ↦ toFun (q n)) (toFun s)

namespace OrthomodularProbability

variable {L : Type*} [SigmaOrthomodularPoset L]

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
theorem map_bot (m : OrthomodularProbability L) : m ⊥ = 0 :=
  m.map_bot'

@[simp]
theorem map_top (m : OrthomodularProbability L) : m ⊤ = 1 :=
  m.map_top'

theorem hasSum_of_pairwise_isOrtho (m : OrthomodularProbability L) {q : ℕ → L}
    (hq : Pairwise (Function.onFun IsOrtho q)) {s : L} (hs : IsLUB (Set.range q) s) :
    HasSum (fun n ↦ m (q n)) (m s) :=
  m.hasSum_of_pairwise_isOrtho' q hq s hs

theorem tsum_of_pairwise_isOrtho (m : OrthomodularProbability L) {q : ℕ → L}
    (hq : Pairwise (Function.onFun IsOrtho q)) {s : L} (hs : IsLUB (Set.range q) s) :
    ∑' n, m (q n) = m s :=
  (m.hasSum_of_pairwise_isOrtho hq hs).tsum_eq

/-- Finite additivity of an orthomodular probability on an orthogonal pair. -/
theorem map_eq_add_of_isOrtho (m : OrthomodularProbability L) {a b c : L}
    (hab : IsOrtho a b) (hc : IsLUB {a, b} c) : m c = m a + m b := by
  let q : ℕ → L
    | 0 => a
    | 1 => b
    | _ + 2 => ⊥
  have hq : Pairwise (Function.onFun IsOrtho q) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact hab
    | 1, 0 => exact hab.symm
    | 0, _ + 2 | 1, _ + 2 | _ + 2, _ => simp [q, Function.onFun]
  have hrange : IsLUB (Set.range q) c := by
    refine ⟨?_, fun u hu ↦ hc.2 fun x hx ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      match n with
      | 0 => exact hc.1 (Set.mem_insert a {b})
      | 1 => exact hc.1 (Set.mem_insert_of_mem a rfl)
      | _ + 2 => exact bot_le
    · rcases hx with rfl | rfl
      · exact hu ⟨0, rfl⟩
      · exact hu ⟨1, rfl⟩
  have hsum := m.hasSum_of_pairwise_isOrtho hq hrange
  have hfin : HasSum (fun n ↦ m (q n)) (∑ n ∈ ({0, 1} : Finset ℕ), m (q n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      match n with
      | 0 => exact absurd (by simp) hn
      | 1 => exact absurd (by simp) hn
      | _ + 2 => simp [q]
  have heq := hsum.unique hfin
  simpa [q] using heq

theorem map_add_compl (m : OrthomodularProbability L) (a : L) : m a + m aᶜ = 1 := by
  simpa [m.map_top] using (m.map_eq_add_of_isOrtho (isOrtho_compl_right a)
    (OrthocomplementedPoset.isLUB_pair_compl a)).symm

theorem map_mono (m : OrthomodularProbability L) {a b : L} (hab : a ≤ b) : m a ≤ m b := by
  obtain ⟨d, hd, hub⟩ := exists_isGLB_pair_compl_of_le hab
  have hortho : IsOrtho a d := (isOrtho_def.2 (hd.1 (Set.mem_insert_of_mem b rfl))).symm
  rw [m.map_eq_add_of_isOrtho hortho hub]
  exact le_self_add

theorem map_le_one (m : OrthomodularProbability L) (a : L) : m a ≤ 1 := by
  simpa only [m.map_top] using m.map_mono (le_top (a := a))

theorem map_ne_top (m : OrthomodularProbability L) (a : L) : m a ≠ ∞ :=
  ((m.map_le_one a).trans_lt ENNReal.one_lt_top).ne

theorem map_compl (m : OrthomodularProbability L) (a : L) : m aᶜ = 1 - m a := by
  have h := m.map_add_compl a
  rw [← h, ENNReal.add_sub_cancel_left (m.map_ne_top a)]

/-- Countable convex mixture of probabilities on a σ-orthomodular poset. -/
noncomputable def mix (m : ℕ → OrthomodularProbability L) (t : ℕ → ℝ≥0∞)
    (ht : ∑' i, t i = 1) : OrthomodularProbability L where
  toFun a := ∑' i, t i * m i a
  map_bot' := by simp
  map_top' := by simpa using ht
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    calc ∑' n, ∑' i, t i * m i (q n)
        = ∑' i, ∑' n, t i * m i (q n) := tsum_comm
      _ = ∑' i, t i * ∑' n, m i (q n) := by simp_rw [ENNReal.tsum_mul_left]
      _ = ∑' i, t i * m i s := by simp_rw [(m _).tsum_of_pairwise_isOrtho hq hs]

@[simp]
theorem mix_apply (m : ℕ → OrthomodularProbability L) (t : ℕ → ℝ≥0∞)
    (ht : ∑' i, t i = 1) (a : L) :
    mix m t ht a = ∑' i, t i * m i a :=
  (rfl)

end OrthomodularProbability

/-- A normalized Borel measure on `ℝ` taking values in a σ-orthomodular poset `L`. It stores
values only on measurable sets so equality is extensional on the measurable sets. -/
structure OrthomodularBorelMeasure (L : Type*) [SigmaOrthomodularPoset L] where
  /-- Evaluate the measure on a measurable subset of `ℝ`. -/
  apply : ∀ E : Set ℝ, MeasurableSet E → L
  /-- The empty set maps to `⊥`. -/
  apply_empty' : apply ∅ MeasurableSet.empty = ⊥
  /-- The whole line maps to `⊤`. -/
  apply_univ' : apply Set.univ MeasurableSet.univ = ⊤
  /-- Disjoint measurable sets map to orthogonal elements. -/
  isOrtho_of_disjoint' :
    ∀ {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F),
      Disjoint E F → IsOrtho (apply E hE) (apply F hF)
  /-- Countable disjoint unions map to least upper bounds. -/
  isLUB_iUnion' :
    ∀ (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n)),
      Pairwise (Function.onFun Disjoint E) →
        IsLUB (Set.range fun n ↦ apply (E n) (hE n))
          (apply (⋃ n, E n) (MeasurableSet.iUnion hE))

namespace OrthomodularBorelMeasure

variable {L : Type*} [SigmaOrthomodularPoset L]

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
  μ.apply_empty'

@[simp]
theorem apply_univ (μ : OrthomodularBorelMeasure L) :
    μ.apply Set.univ MeasurableSet.univ = ⊤ :=
  μ.apply_univ'

theorem isOrtho_of_disjoint (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : Disjoint E F) :
    IsOrtho (μ.apply E hE) (μ.apply F hF) :=
  μ.isOrtho_of_disjoint' hE hF hEF

theorem isLUB_iUnion (μ : OrthomodularBorelMeasure L) (E : ℕ → Set ℝ)
    (hE : ∀ n, MeasurableSet (E n)) (hdisj : Pairwise (Function.onFun Disjoint E)) :
    IsLUB (Set.range fun n ↦ μ.apply (E n) (hE n))
      (μ.apply (⋃ n, E n) (MeasurableSet.iUnion hE)) :=
  μ.isLUB_iUnion' E hE hdisj

theorem apply_congr (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E = F) :
    μ.apply E hE = μ.apply F hF := by
  subst h
  rfl

theorem isLUB_union_of_disjoint (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hdisj : Disjoint E F) :
    IsLUB {μ.apply E hE, μ.apply F hF} (μ.apply (E ∪ F) (hE.union hF)) := by
  let S : ℕ → Set ℝ
    | 0 => E
    | 1 => F
    | _ + 2 => ∅
  have hS : ∀ n, MeasurableSet (S n)
    | 0 => hE
    | 1 => hF
    | _ + 2 => MeasurableSet.empty
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact hdisj
    | 1, 0 => exact hdisj.symm
    | 0, _ + 2 | 1, _ + 2 | _ + 2, _ => simp [S, Function.onFun]
  have hunion : (⋃ n, S n) = E ∪ F := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      match n with
      | 0 => exact .inl hn
      | 1 => exact .inr hn
      | _ + 2 => exact False.elim hn
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  have hlub := μ.isLUB_iUnion S hS hSd
  rw [μ.apply_congr (MeasurableSet.iUnion hS) (hE.union hF) hunion] at hlub
  refine ⟨?_, fun u hu ↦ hlub.2 ?_⟩
  · rintro _ (rfl | rfl)
    · exact hlub.1 ⟨0, rfl⟩
    · exact hlub.1 ⟨1, rfl⟩
  · rintro _ ⟨n, rfl⟩
    match n with
    | 0 => exact hu (Set.mem_insert _ _)
    | 1 => exact hu (Set.mem_insert_of_mem _ rfl)
    | n + 2 =>
      change μ.apply (S (n + 2)) (hS (n + 2)) ≤ u
      rw [μ.apply_congr (hS (n + 2)) MeasurableSet.empty rfl, μ.apply_empty]
      exact bot_le

theorem apply_compl (μ : OrthomodularBorelMeasure L) {E : Set ℝ} (hE : MeasurableSet E) :
    μ.apply Eᶜ hE.compl = (μ.apply E hE)ᶜ := by
  have hortho := μ.isOrtho_of_disjoint hE hE.compl disjoint_compl_right
  have hlub : IsLUB {μ.apply E hE, μ.apply Eᶜ hE.compl} ⊤ := by
    have h := μ.isLUB_union_of_disjoint hE hE.compl disjoint_compl_right
    rwa [μ.apply_congr (hE.union hE.compl) MeasurableSet.univ (union_compl_self E),
      μ.apply_univ] at h
  have hglb := isGLB_compl_of_isOrtho_of_isLUB hortho hlub
  have htop_glb : IsGLB {⊤, (μ.apply E hE)ᶜ} (μ.apply E hE)ᶜ :=
    ⟨by rintro _ (rfl | rfl) <;> simp, fun _ hu ↦ hu (by simp)⟩
  exact hglb.unique htop_glb

theorem apply_mono (μ : OrthomodularBorelMeasure L) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : E ⊆ F) :
    μ.apply E hE ≤ μ.apply F hF := by
  have h := μ.isLUB_union_of_disjoint hE (hF.diff hE) disjoint_sdiff_self_right
  rw [μ.apply_congr (hE.union (hF.diff hE)) hF (union_sdiff_cancel hEF)] at h
  exact h.1 (by simp)

/-- Pushforward of an `L`-valued Borel measure along a measurable map `f : ℝ → ℝ`. -/
def map (μ : OrthomodularBorelMeasure L) (f : ℝ → ℝ) (hf : Measurable f) :
    OrthomodularBorelMeasure L where
  apply E hE := μ.apply (f ⁻¹' E) (hf hE)
  apply_empty' := μ.apply_congr (hf MeasurableSet.empty) MeasurableSet.empty preimage_empty
    |>.trans μ.apply_empty
  apply_univ' := μ.apply_congr (hf MeasurableSet.univ) MeasurableSet.univ preimage_univ
    |>.trans μ.apply_univ
  isOrtho_of_disjoint' hE hF hEF :=
    μ.isOrtho_of_disjoint (hf hE) (hf hF) (hEF.preimage f)
  isLUB_iUnion' E hE hdisj := by
    have h := μ.isLUB_iUnion (fun n ↦ f ⁻¹' E n) (fun n ↦ hf (hE n))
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

private noncomputable def binaryFun (a : L) (E : Set ℝ) : L :=
  letI := Classical.propDecidable
  if (1 : ℝ) ∈ E then (if (0 : ℝ) ∈ E then ⊤ else a)
  else (if (0 : ℝ) ∈ E then aᶜ else ⊥)

private theorem binaryFun_isLUB_iUnion (a : L) (E : ℕ → Set ℝ) :
    IsLUB (Set.range fun n ↦ binaryFun a (E n)) (binaryFun a (⋃ n, E n)) := by
  classical
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    by_cases h1n : (1 : ℝ) ∈ E n <;> by_cases h0n : (0 : ℝ) ∈ E n
    · have h1u : (1 : ℝ) ∈ ⋃ m, E m := mem_iUnion.2 ⟨n, h1n⟩
      have h0u : (0 : ℝ) ∈ ⋃ m, E m := mem_iUnion.2 ⟨n, h0n⟩
      simp [binaryFun, h1n, h0n, h1u, h0u]
    · have h1u : (1 : ℝ) ∈ ⋃ m, E m := mem_iUnion.2 ⟨n, h1n⟩
      simp only [binaryFun, h1n, h0n, h1u, ↓reduceIte]
      split_ifs <;> simp
    · have h0u : (0 : ℝ) ∈ ⋃ m, E m := mem_iUnion.2 ⟨n, h0n⟩
      simp only [binaryFun, h1n, h0n, h0u, ↓reduceIte]
      split_ifs <;> simp
    · simp [binaryFun, h1n, h0n]
  · by_cases h1u : (1 : ℝ) ∈ ⋃ m, E m <;> by_cases h0u : (0 : ℝ) ∈ ⋃ m, E m
    · simp only [binaryFun, h1u, h0u, ↓reduceIte]
      obtain ⟨n1, hn1⟩ := mem_iUnion.1 h1u
      obtain ⟨n0, hn0⟩ := mem_iUnion.1 h0u
      refine (OrthocomplementedPoset.isLUB_pair_compl a).2 ?_
      rintro x (rfl | rfl)
      · have h := hu ⟨n1, rfl⟩
        by_cases h0n1 : (0 : ℝ) ∈ E n1
        · simp only [binaryFun, hn1, h0n1, ↓reduceIte] at h; exact le_top.trans h
        · simpa only [binaryFun, hn1, h0n1, ↓reduceIte] using h
      · have h := hu ⟨n0, rfl⟩
        by_cases h1n0 : (1 : ℝ) ∈ E n0
        · simp only [binaryFun, h1n0, hn0, ↓reduceIte] at h; exact le_top.trans h
        · simpa only [binaryFun, h1n0, hn0, ↓reduceIte] using h
    · obtain ⟨n1, hn1⟩ := mem_iUnion.1 h1u
      have h0n1 : (0 : ℝ) ∉ E n1 := fun h0 ↦ h0u (mem_iUnion.2 ⟨n1, h0⟩)
      simpa only [binaryFun, h1u, h0u, hn1, h0n1, ↓reduceIte] using hu ⟨n1, rfl⟩
    · obtain ⟨n0, hn0⟩ := mem_iUnion.1 h0u
      have h1n0 : (1 : ℝ) ∉ E n0 := fun h1 ↦ h1u (mem_iUnion.2 ⟨n0, h1⟩)
      simpa only [binaryFun, h1u, h0u, h1n0, hn0, ↓reduceIte] using hu ⟨n0, rfl⟩
    · simp [binaryFun, h1u, h0u]

/-- The binary `L`-valued Borel measure supported on `{0, 1}` corresponding to `a : L`. -/
noncomputable def binary (a : L) : OrthomodularBorelMeasure L where
  apply E _ := binaryFun a E
  apply_empty' := by simp [binaryFun]
  apply_univ' := by simp [binaryFun]
  isOrtho_of_disjoint' {E F} _ _ hEF := by
    classical
    have h1 : ¬((1 : ℝ) ∈ E ∧ (1 : ℝ) ∈ F) := fun h ↦ Set.disjoint_left.1 hEF h.1 h.2
    have h0 : ¬((0 : ℝ) ∈ E ∧ (0 : ℝ) ∈ F) := fun h ↦ Set.disjoint_left.1 hEF h.1 h.2
    by_cases h1E : (1 : ℝ) ∈ E <;> by_cases h0E : (0 : ℝ) ∈ E <;>
      by_cases h1F : (1 : ℝ) ∈ F <;> by_cases h0F : (0 : ℝ) ∈ F <;>
      simp_all [binaryFun]
  isLUB_iUnion' E _ _ := binaryFun_isLUB_iUnion a E

@[simp]
theorem binary_apply_singleton_one (a : L) :
    (binary a).apply {1} (measurableSet_singleton 1) = a := by
  simp [binary, binaryFun]

@[simp]
theorem binary_apply_singleton_zero (a : L) :
    (binary a).apply {0} (measurableSet_singleton 0) = aᶜ := by
  simp [binary, binaryFun]

theorem binary_apply_pair_zero_one (a : L) :
    (binary a).apply {0, 1}
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)) = ⊤ := by
  simp [binary, binaryFun]

theorem binary_apply_of_mem_of_mem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∈ E) (h0 : (0 : ℝ) ∈ E) : (binary a).apply E hE = ⊤ := by
  simp [binary, binaryFun, h1, h0]

theorem binary_apply_of_mem_of_notMem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∈ E) (h0 : (0 : ℝ) ∉ E) : (binary a).apply E hE = a := by
  simp [binary, binaryFun, h1, h0]

theorem binary_apply_of_notMem_of_mem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∉ E) (h0 : (0 : ℝ) ∈ E) : (binary a).apply E hE = aᶜ := by
  simp [binary, binaryFun, h1, h0]

theorem binary_apply_of_notMem_of_notMem (a : L) {E : Set ℝ} (hE : MeasurableSet E)
    (h1 : (1 : ℝ) ∉ E) (h0 : (0 : ℝ) ∉ E) : (binary a).apply E hE = ⊥ := by
  simp [binary, binaryFun, h1, h0]

theorem binary_map_indicator (a : L) {E : Set ℝ} (hE : MeasurableSet E) :
    (binary a).apply E hE =
      ((binary a).map (E.indicator fun _ ↦ (1 : ℝ))
        (measurable_const.indicator hE)).apply {1} (measurableSet_singleton 1) := by
  rw [map_apply]
  refine (binary a).apply_congr hE _ ?_
  ext x
  simp

/-- Build a discrete `L`-valued Borel measure supported on the natural numbers from a pairwise
orthogonal sequence whose least upper bound is `⊤`. -/
noncomputable def ofPairwiseOrtho (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (htop : IsLUB (Set.range r) ⊤) : OrthomodularBorelMeasure L where
  apply E _ := subjoin r hr {k : ℕ | (k : ℝ) ∈ E}
  apply_empty' := subjoin_empty r hr
  apply_univ' := (isLUB_subjoin_univ r hr).unique htop
  isOrtho_of_disjoint' _ _ hEF :=
    isOrtho_subjoin_of_disjoint r hr (disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hEF h1 h2)
  isLUB_iUnion' E _ _ := by
    have heq : {k : ℕ | (k : ℝ) ∈ ⋃ n, E n} = ⋃ n, {k : ℕ | (k : ℝ) ∈ E n} := by
      ext k; simp
    simpa only [heq] using isLUB_subjoin_iUnion r hr fun n ↦ {k : ℕ | (k : ℝ) ∈ E n}

theorem ofPairwiseOrtho_apply_natCast (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (htop : IsLUB (Set.range r) ⊤) (k : ℕ) :
    (ofPairwiseOrtho r hr htop).apply {(k : ℝ)} (measurableSet_singleton _) = r k := by
  have heq : {j : ℕ | (j : ℝ) ∈ ({(k : ℝ)} : Set ℝ)} = {k} := by
    ext j
    simp [Nat.cast_inj]
  change subjoin r hr {j : ℕ | (j : ℝ) ∈ ({(k : ℝ)} : Set ℝ)} = r k
  rw [heq, subjoin_singleton]

private theorem pairwise_isOrtho_cons_compl (q : ℕ → L) (hq : Pairwise (Function.onFun IsOrtho q))
    {s : L} (hs : IsLUB (Set.range q) s) :
    Pairwise (Function.onFun IsOrtho fun k ↦ match k with | 0 => sᶜ | n + 1 => q n) := by
  intro i j hij
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 0, n + 1 => exact (isOrtho_def.2 (hs.1 ⟨n, rfl⟩ |>.trans (by rw [compl_compl_eq]))).symm
  | n + 1, 0 => exact isOrtho_def.2 (hs.1 ⟨n, rfl⟩ |>.trans (by rw [compl_compl_eq]))
  | n + 1, m + 1 => exact hq (by omega)

theorem ofPairwiseOrtho_apply_range_succ (q : ℕ → L) (hq : Pairwise (Function.onFun IsOrtho q))
    {s : L} (hs : IsLUB (Set.range q) s) :
    let r : ℕ → L := fun k ↦ match k with | 0 => sᶜ | n + 1 => q n
    ∃ (hr : Pairwise (Function.onFun IsOrtho r)) (htop : IsLUB (Set.range r) ⊤),
      (ofPairwiseOrtho r hr htop).apply
        (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
        (Set.countable_range _).measurableSet = s := by
  intro r
  have hr : Pairwise (Function.onFun IsOrtho r) := pairwise_isOrtho_cons_compl q hq hs
  have htop : IsLUB (Set.range r) ⊤ := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    have hsu : s ≤ u := hs.2 fun _ ⟨n, hn⟩ ↦ hn ▸ hu ⟨n + 1, rfl⟩
    exact (OrthocomplementedPoset.isLUB_pair_compl s).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hsu
      · exact hu ⟨0, rfl⟩
  refine ⟨hr, htop, ?_⟩
  have hset : {k : ℕ | (k : ℝ) ∈ Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)} =
      {k : ℕ | ∃ n : ℕ, k = n + 1} := by
    ext k
    simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by exact_mod_cast hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, by simp [hn]⟩⟩
  change subjoin r hr {k : ℕ | (k : ℝ) ∈ Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)} = s
  rw [hset]
  exact le_antisymm ((subjoin_le_iff r hr _).2 fun _ ⟨n, hn⟩ ↦ hn ▸ hs.1 ⟨n, rfl⟩)
    (hs.2 fun _ ⟨n, hn⟩ ↦ hn ▸ le_subjoin_of_mem r hr (I := {k : ℕ | ∃ m : ℕ, k = m + 1}) ⟨n, rfl⟩)

end OrthomodularBorelMeasure

namespace OrthomodularProbability

variable {L : Type*} [SigmaOrthomodularPoset L]

/-- Pair a probability `m` on `L` with an `L`-valued Borel measure `μ` to obtain a real Borel
probability measure. -/
noncomputable def toMeasure (m : OrthomodularProbability L) (μ : OrthomodularBorelMeasure L) :
    Measure ℝ :=
  Measure.ofMeasurable (fun E hE ↦ m (μ.apply E hE)) (by simp)
    (fun E hE hdisj ↦ by
      have hortho : Pairwise (Function.onFun IsOrtho fun n ↦ μ.apply (E n) (hE n)) :=
        fun _ _ hij ↦ μ.isOrtho_of_disjoint (hE _) (hE _) (hdisj hij)
      exact (m.tsum_of_pairwise_isOrtho hortho (μ.isLUB_iUnion E hE hdisj)).symm)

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

theorem toMeasure_binary_pair_zero_one (m : OrthomodularProbability L) (a : L) :
    m.toMeasure (OrthomodularBorelMeasure.binary a) {0, 1} = 1 := by
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rw [toMeasure_apply m _ hm, OrthomodularBorelMeasure.binary_apply_pair_zero_one, m.map_top]

theorem toMeasure_binary_singleton_one (m : OrthomodularProbability L) (a : L) :
    m.toMeasure (OrthomodularBorelMeasure.binary a) {1} = m a := by
  rw [toMeasure_apply m _ (measurableSet_singleton 1),
    OrthomodularBorelMeasure.binary_apply_singleton_one]

theorem toMeasure_mix (m : ℕ → OrthomodularProbability L) (t : ℕ → ℝ≥0∞)
    (ht : ∑' i, t i = 1) (μ : OrthomodularBorelMeasure L) :
    (mix m t ht).toMeasure μ = Measure.sum fun i ↦ t i • (m i).toMeasure μ := by
  ext E hE
  rw [toMeasure_apply _ μ hE, mix_apply, Measure.sum_apply _ hE]
  simp_rw [_root_.smul_apply, smul_eq_mul, toMeasure_apply _ μ hE]

end OrthomodularProbability

end TauCeti
