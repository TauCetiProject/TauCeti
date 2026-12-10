/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GraphicalModel.CondIndep

/-!
# The chain rule and the factorization criterion for conditional independence

For a law `p` on finitely many variables with finite state spaces, and any sets of variables
`A`, `B`, `D`, `S`, the conditional independence `A ⊥ (B ∪ D) | S` holds if and only if
`A ⊥ B | S` and `A ⊥ D | S ∪ B`. The forward direction contains *decomposition*
(`A ⊥ (B ∪ D) | S` gives `A ⊥ B | S`) and *weak union* (it gives `A ⊥ D | S ∪ B`); the converse
is *contraction*. No positivity and no disjointness of the sets is assumed.

Together with symmetry, these are Dawid's axioms of conditional independence (the semi-graphoid
axioms). The implications from the global to the local to the pairwise Markov property of a
graph follow from them; the converse implications also need positivity and the intersection
property.

The *factorization criterion* says that if `p = f * g`, with `f` a function of the variables in
`A ∪ S` and `g` a function of those in `B ∪ S`, and `A ∩ B ⊆ S`, then `A ⊥ B | S`; when moreover
`A ∪ B ∪ S` contains every variable, this is a characterization.

## Main statements

* `TauCeti.GraphicalModel.CondIndep.mono_right`, `TauCeti.GraphicalModel.CondIndep.mono_left`:
  decomposition, `A ⊥ C | S` gives `A ⊥ B | S` for `B ⊆ C`, and similarly on the left.
* `TauCeti.GraphicalModel.condIndep_union_iff`: the chain rule, `A ⊥ (B ∪ D) | S` if and only if
  `A ⊥ B | S` and `A ⊥ D | S ∪ B`.
* `TauCeti.GraphicalModel.condIndep_of_eq_mul`: the factorization criterion, if `p = f * g` with
  `f` a function of the variables in `A ∪ S` and `g` one of those in `B ∪ S`, and `A ∩ B ⊆ S`,
  then `A ⊥ B | S`.
* `TauCeti.GraphicalModel.condIndep_iff_exists_eq_mul`: when `A ∪ B ∪ S` contains every variable
  and `A ∩ B ⊆ S`, `A ⊥ B | S` holds exactly when `p` is such a product.

## Implementation notes

Decomposition first sums the defining identity over the values of the dropped variables outside
`A ∪ S`. The dropped variables in `A` are almost surely determined by those in `S`, so dropping
them does not change the margins at configurations where `p(x_{A ∪ S})` is positive. Weak union
and contraction multiply the defining identities by a margin, which is cancelled where it is
positive; where it vanishes, both sides vanish.

The factorization criterion is first proved when `A`, `B`, `S` partition the variables, by
splitting the sum defining `p(x_S)` into a product of the two sums that the margins on `A ∪ S`
and on `B ∪ S` leave; the general case enlarges `A` to the variables outside `B ∪ S`.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Theorem 2.4, Theorem 2.6, properties 2 to 4, and Remark 2.7.
* A. P. Dawid, *Conditional independence in statistical theory*, J. Roy. Statist. Soc. Ser. B 41
  (1979), 1–31.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.GraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {p : (∀ v, X v) → ℝ≥0} {A B C D S : Finset V}

/-- Decomposition when the dropped variables lie outside `A ∪ S`: the defining identity of
`A ⊥ C | S`, summed over the values of the variables in `C \ B`, is that of `A ⊥ B | S`. -/
private theorem CondIndep.mono_right_of_disjoint (h : CondIndep p A C S) (hBC : B ⊆ C)
    (hdisj : Disjoint (C \ B) (A ∪ S)) : CondIndep p A B S := condIndep_iff.2 fun x => by
  set F := univ.filter fun y : ∀ v, X v => ∀ v ∉ C \ B, y v = x v
  have hagree : ∀ y ∈ F, ∀ v ∈ A ∪ S, y v = x v :=
    fun y hy v hv => (mem_filter.1 hy).2 v (disjoint_right.1 hdisj hv)
  have hS : ∀ y ∈ F, margin p S y = margin p S x :=
    fun y hy => dependsOn_margin fun v hv => hagree y hy v (mem_union_right A hv)
  have hAS : ∀ y ∈ F, margin p (A ∪ S) y = margin p (A ∪ S) x :=
    fun y hy => dependsOn_margin (hagree y hy)
  have hout : ∀ v ∈ C, v ∉ B → v ∉ A ∧ v ∉ S := fun v hC hB => by
    simpa using disjoint_left.1 hdisj (mem_sdiff.2 ⟨hC, hB⟩)
  obtain ⟨hABS, hBS⟩ : (A ∪ C ∪ S) \ (C \ B) = A ∪ B ∪ S ∧ (C ∪ S) \ (C \ B) = B ∪ S := by
    constructor <;> ext v <;> grind [hout v, @hBC v]
  calc margin p S x * margin p (A ∪ B ∪ S) x
      = margin p S x * ∑ y ∈ F, margin p (A ∪ C ∪ S) y := by
        rw [sum_margin_eq_margin_sdiff
          (sdiff_subset.trans (subset_union_right.trans subset_union_left)), hABS]
    _ = ∑ y ∈ F, margin p S y * margin p (A ∪ C ∪ S) y := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => by rw [hS y hy]
    _ = ∑ y ∈ F, margin p (A ∪ S) y * margin p (C ∪ S) y :=
        sum_congr rfl fun y _ => condIndep_iff.1 h y
    _ = margin p (A ∪ S) x * ∑ y ∈ F, margin p (C ∪ S) y := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => by rw [hAS y hy]
    _ = margin p (A ∪ S) x * margin p (B ∪ S) x := by
        rw [sum_margin_eq_margin_sdiff (sdiff_subset.trans subset_union_left), hBS]

/-- Decomposition: if `A ⊥ C | S` and `B ⊆ C`, then `A ⊥ B | S`. -/
theorem CondIndep.mono_right (h : CondIndep p A C S) (hBC : B ⊆ C) : CondIndep p A B S :=
  condIndep_iff.2 fun x => by
    -- The variables of `C` in `A ∪ S`: those in `A` are almost surely determined by `S`.
    set F := C ∩ (A ∪ S)
    have hF : F ⊆ A ∪ S := inter_subset_right
    have hdisj : ∀ E, Disjoint (C \ (E ∪ F)) (A ∪ S) := fun E => by
      rw [disjoint_left]
      intro v
      simp only [F, mem_sdiff, mem_union, mem_inter]
      tauto
    have h₁ : CondIndep p A (B ∪ F) S :=
      h.mono_right_of_disjoint (union_subset hBC inter_subset_left) (hdisj B)
    have h₂ : CondIndep p A F S :=
      h.mono_right_of_disjoint inter_subset_left (by simpa using hdisj ∅)
    rcases eq_or_ne (margin p (A ∪ S) x) 0 with h0 | h0
    · have : margin p (A ∪ B ∪ S) x = 0 :=
        margin_eq_zero_of_subset (union_subset_union_left subset_union_left) h0
      rw [h0, this, mul_zero, zero_mul]
    · -- Given the variables in `S`, those in `F` almost surely take their values at `x`.
      have e₂ := condIndep_iff.1 h₂ x
      rw [union_right_comm, union_eq_left.2 hF, mul_comm, mul_right_inj' h0] at e₂
      have hFBS : margin p (F ∪ (B ∪ S)) x = margin p (B ∪ S) x :=
        margin_union_eq_iff.2 fun y hy hp => margin_union_eq_iff.1 e₂.symm y
          (fun v hv => hy v (mem_union_right B hv)) hp
      have s₁ : A ∪ (B ∪ F) ∪ S = A ∪ B ∪ S := by
        ext v
        grind [@hF v]
      have s₂ : B ∪ F ∪ S = F ∪ (B ∪ S) := by ac_rfl
      have e₁ := condIndep_iff.1 h₁ x
      rwa [s₁, s₂, hFBS] at e₁

/-- Decomposition on the left: if `C ⊥ A | S` and `B ⊆ C`, then `B ⊥ A | S`. -/
theorem CondIndep.mono_left (h : CondIndep p C A S) (hBC : B ⊆ C) : CondIndep p B A S :=
  (h.symm.mono_right hBC).symm

/-- The chain rule for conditional independence: `A ⊥ (B ∪ D) | S` holds if and only if
`A ⊥ B | S` and `A ⊥ D | S ∪ B`. The forward direction is decomposition and weak union, the
converse is contraction. -/
theorem condIndep_union_iff :
    CondIndep p A (B ∪ D) S ↔ CondIndep p A B S ∧ CondIndep p A D (S ∪ B) := by
  -- The sets of variables in the three identities, in a common form.
  have e₁ : S ∪ B = B ∪ S := union_comm S B
  have e₂ : A ∪ D ∪ (S ∪ B) = A ∪ (B ∪ D) ∪ S := by ac_rfl
  have e₃ : A ∪ (S ∪ B) = A ∪ B ∪ S := by ac_rfl
  have e₄ : D ∪ (S ∪ B) = B ∪ D ∪ S := by ac_rfl
  have hBS : B ∪ S ⊆ A ∪ (B ∪ D) ∪ S := by
    intro v
    simp only [mem_union]
    tauto
  refine ⟨fun h => ⟨h.mono_right subset_union_left, condIndep_iff.2 fun x => ?_⟩,
    fun ⟨hB, hD⟩ => condIndep_iff.2 fun x => ?_⟩
  · -- Weak union: multiply by `p(x_S)`, which is cancelled where it is positive.
    have h₁ := condIndep_iff.1 h x
    have h₂ := condIndep_iff.1 (h.mono_right subset_union_left) x
    rw [e₂, e₃, e₄, e₁]
    rcases eq_or_ne (margin p S x) 0 with h0 | h0
    · have hBS : margin p (B ∪ S) x = 0 := margin_eq_zero_of_subset subset_union_right h0
      have hABS' : margin p (A ∪ B ∪ S) x = 0 := margin_eq_zero_of_subset subset_union_right h0
      rw [hBS, hABS', zero_mul, zero_mul]
    · refine mul_left_cancel₀ h0 ?_
      calc margin p S x * (margin p (B ∪ S) x * margin p (A ∪ (B ∪ D) ∪ S) x)
          = margin p (B ∪ S) x * (margin p S x * margin p (A ∪ (B ∪ D) ∪ S) x) := by ring
        _ = margin p (B ∪ D ∪ S) x * (margin p (A ∪ S) x * margin p (B ∪ S) x) := by
          rw [h₁]; ring
        _ = margin p S x * (margin p (A ∪ B ∪ S) x * margin p (B ∪ D ∪ S) x) := by
          rw [← h₂]; ring
  · -- Contraction: multiply by `p(x_{B ∪ S})`, which is cancelled where it is positive.
    have h₁ := condIndep_iff.1 hB x
    have h₂ := condIndep_iff.1 hD x
    rw [e₂, e₃, e₄, e₁] at h₂
    rcases eq_or_ne (margin p (B ∪ S) x) 0 with h0 | h0
    · have hABDS : margin p (A ∪ (B ∪ D) ∪ S) x = 0 := margin_eq_zero_of_subset hBS h0
      have hBDS : margin p (B ∪ D ∪ S) x = 0 :=
        margin_eq_zero_of_subset (union_subset_union_left subset_union_left) h0
      rw [hABDS, hBDS, mul_zero, mul_zero]
    · refine mul_left_cancel₀ h0 ?_
      calc margin p (B ∪ S) x * (margin p S x * margin p (A ∪ (B ∪ D) ∪ S) x)
          = margin p S x * (margin p (B ∪ S) x * margin p (A ∪ (B ∪ D) ∪ S) x) := by ring
        _ = margin p (B ∪ D ∪ S) x * (margin p S x * margin p (A ∪ B ∪ S) x) := by
          rw [h₂]; ring
        _ = margin p (B ∪ S) x * (margin p (A ∪ S) x * margin p (B ∪ D ∪ S) x) := by
          rw [h₁]; ring

/-! ### The factorization criterion of conditional independence -/

section Factorization

variable {f g : (∀ v, X v) → ℝ≥0}

/-- When every variable outside `A` lies in `B ∪ S`, a configuration `y` agreeing with `x` on
`A ∪ S` and a configuration `z` agreeing with `x` on `B ∪ S` combine into the configuration equal
to `z` on `A` and to `y` off `A`. So, for `f` a function of the variables in `A ∪ S` and `g` one of
those in `B ∪ S`, the sum of `f * g` over the configurations agreeing with `x` on `S` is the
product of the sum of `g` over the first kind and the sum of `f` over the second. -/
private theorem sum_mul_sum_eq_sum_mul (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hoff : ∀ v, v ∉ A → v ∈ B ∪ S) (hf : DependsOn f (A ∪ S : Set V))
    (hg : DependsOn g (B ∪ S : Set V)) (x : ∀ v, X v) :
    (∑ y ∈ univ.filter fun y : ∀ v, X v => ∀ v ∈ A ∪ S, y v = x v, g y) *
      ∑ z ∈ univ.filter fun z : ∀ v, X v => ∀ v ∈ B ∪ S, z v = x v, f z =
      ∑ w ∈ univ.filter fun w : ∀ v, X v => ∀ v ∈ S, w v = x v, f w * g w := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun yz => A.piecewise yz.2 yz.1)
    (fun w => (A.piecewise x w, A.piecewise w x)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, z⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    intro v hv
    rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAS hv)]
    exact h.1 v (mem_union_right A hv)
  · intro w hw
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_union] at hw ⊢
    constructor
    · rintro v (hv | hv)
      · rw [piecewise_eq_of_mem _ _ _ hv]
      · rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAS hv), hw v hv]
    · rintro v hv
      have hvA : v ∉ A := fun h' => hv.elim (disjoint_left.1 hAB h') (disjoint_left.1 hAS h')
      rw [piecewise_eq_of_notMem _ _ _ hvA]
  · rintro ⟨y, z⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> by_cases hv : v ∈ A
    · simp only [piecewise_eq_of_mem _ _ _ hv]
      exact (h.1 v (mem_union_left S hv)).symm
    · simp only [piecewise_eq_of_notMem _ _ _ hv]
    · simp only [piecewise_eq_of_mem _ _ _ hv]
    · simp only [piecewise_eq_of_notMem _ _ _ hv]
      exact (h.2 v (hoff v hv)).symm
  · intro w _
    ext v
    by_cases hv : v ∈ A <;> simp [piecewise_eq_of_mem, piecewise_eq_of_notMem, hv]
  · rintro ⟨y, z⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h
    dsimp only
    rw [mul_comm]
    congr 1
    · refine hf fun v hv => ?_
      by_cases hvA : v ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hvA]
      · have hvS : v ∈ S := by simpa [hvA] using hv
        rw [piecewise_eq_of_notMem _ _ _ hvA, h.1 v (mem_union_right A hvS),
          h.2 v (mem_union_right B hvS)]
    · refine hg fun v hv => ?_
      have hvA : v ∉ A := fun h' => by
        rcases hv with hv | hv
        exacts [disjoint_left.1 hAB h' hv, disjoint_left.1 hAS h' hv]
      rw [piecewise_eq_of_notMem _ _ _ hvA]

/-- The factorization criterion when `A`, `B`, `S` cover all the variables and `A` is disjoint
from `B` and from `S`. -/
private theorem condIndep_of_eq_mul_of_partition (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hcover : A ∪ B ∪ S = univ) (hf : DependsOn f (A ∪ S : Set V))
    (hg : DependsOn g (B ∪ S : Set V)) (hp : ∀ x, p x = f x * g x) : CondIndep p A B S :=
  condIndep_iff.2 fun x => by
    have hoff : ∀ v, v ∉ A → v ∈ B ∪ S := fun v hv => by
      have := mem_univ v
      rw [← hcover, union_assoc, mem_union] at this
      exact this.resolve_left hv
    -- The margins on `A ∪ S` and on `B ∪ S` pull out the factor that is constant there.
    have hmA : margin p (A ∪ S) x =
        f x * ∑ y ∈ univ.filter fun y : ∀ v, X v => ∀ v ∈ A ∪ S, y v = x v, g y := by
      rw [margin_def, mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [hp, hf fun v hv => (mem_filter.1 hy).2 v (by simpa using hv)]
    have hmB : margin p (B ∪ S) x =
        g x * ∑ z ∈ univ.filter fun z : ∀ v, X v => ∀ v ∈ B ∪ S, z v = x v, f z := by
      rw [margin_def, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [hp, hg fun v hv => (mem_filter.1 hz).2 v (by simpa using hv), mul_comm]
    have hmS : margin p S x = _ := (margin_def.trans (sum_congr rfl fun w _ => hp w)).trans
      (sum_mul_sum_eq_sum_mul hAB hAS hoff hf hg x).symm
    rw [hcover, margin_univ, hp, hmA, hmB, hmS]
    ring

/-- The factorization criterion of conditional independence: if `p = f * g`, where `f` depends
only on the variables in `A ∪ S` and `g` only on those in `B ∪ S`, and `A ∩ B ⊆ S`, then
`A ⊥ B | S`. -/
theorem condIndep_of_eq_mul (hAB : A ∩ B ⊆ S) (hf : DependsOn f (A ∪ S : Set V))
    (hg : DependsOn g (B ∪ S : Set V)) (hp : ∀ x, p x = f x * g x) : CondIndep p A B S := by
  -- Enlarge `A` to all the variables outside `B ∪ S`, which `f` may also depend on.
  set A' := (B ∪ S)ᶜ
  have hA : A \ S ⊆ A' := fun v hv => by
    simp only [A', mem_compl, mem_union, not_or, mem_sdiff] at hv ⊢
    exact ⟨fun hB => hv.2 (hAB (mem_inter.2 ⟨hv.1, hB⟩)), hv.2⟩
  have hcover : A' ∪ (B \ S) ∪ S = univ := by
    ext v
    simp only [A', mem_union, mem_compl, mem_sdiff, mem_univ, iff_true]
    tauto
  have h := condIndep_of_eq_mul_of_partition (A := A') (B := B \ S) (S := S)
    (disjoint_left.2 fun v hv hv' => by simp_all [A']) (disjoint_left.2 fun v hv hv' => by
      simp_all [A'])
    hcover (hf.mono fun v hv => by
      simp only [A', Set.mem_union, mem_coe, mem_compl, mem_union, not_or] at hv ⊢
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · exact Or.inl ⟨fun hB => hvS (hAB (mem_inter.2 ⟨hv.resolve_right hvS, hB⟩)), hvS⟩)
    (by simpa only [coe_sdiff, Set.sdiff_union_self] using hg) hp
  exact condIndep_sdiff_iff.1 (h.mono_left hA)

/-- When `A ∪ B ∪ S` contains every variable and `A ∩ B ⊆ S`, the factorization criterion is a
characterization: `A ⊥ B | S` holds exactly when `p = f * g` with `f` a function of the variables
in `A ∪ S` and `g` one of those in `B ∪ S`. -/
theorem condIndep_iff_exists_eq_mul (hAB : A ∩ B ⊆ S) (hcover : A ∪ B ∪ S = univ) :
    CondIndep p A B S ↔ ∃ f g : (∀ v, X v) → ℝ≥0, DependsOn f (A ∪ S : Set V) ∧
      DependsOn g (B ∪ S : Set V) ∧ ∀ x, p x = f x * g x := by
  refine ⟨fun h => ?_, fun ⟨f, g, hf, hg, hp⟩ => condIndep_of_eq_mul (p := p) hAB hf hg hp⟩
  -- The factors `p(x_{A ∪ S}) / p(x_S)` and `p(x_{B ∪ S})`.
  refine ⟨fun x => margin p (A ∪ S) x / margin p S x, margin p (B ∪ S),
    fun x y hxy => ?_, by simpa only [coe_union] using dependsOn_margin (p := p) (A := B ∪ S),
    fun x => ?_⟩
  · dsimp only
    rw [dependsOn_margin (by simpa only [coe_union] using hxy),
      dependsOn_margin fun v hv => hxy v (Set.mem_union_right _ hv)]
  · have hx := condIndep_iff.1 h x
    rw [hcover, margin_univ] at hx
    dsimp only
    rcases eq_or_ne (margin p S x) 0 with h0 | h0
    · rw [h0, div_zero, zero_mul]
      exact nonpos_iff_eq_zero.1 (le_margin.trans_eq h0)
    · rw [div_mul_eq_mul_div, ← hx, mul_div_cancel_left₀ _ h0]

end Factorization

end TauCeti.GraphicalModel
