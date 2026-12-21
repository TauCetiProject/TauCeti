/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Rat.Cast.Order

/-!
# Sign types and the integer vectors representing them

In the combinatorics of the intersection graphs of Dehn surgery (Gordon–Luecke, Gordon), a set of
faces of one graph is recorded by integer vectors indexed by a finite set `ι` of labels (the
intervals between consecutive labels around a vertex), and what matters is which *sign types*
these vectors realise.

A **type** is a function `τ : ι → ℤˣ`, a choice of sign for every coordinate. An integer vector
`a : ι → ℤ` **represents** `τ` (`TauCeti.RepresentsType`) if `Σ |aᵢ| ≥ 2` and `a` lies in the
closed orthant of `τ` or of `-τ`: there is a global sign `η` with `0 ≤ η τᵢ aᵢ` for every `i`,
equivalently `sign aᵢ = η τᵢ` whenever `aᵢ ≠ 0` (`TauCeti.representsType_iff_sign`). A set of
vectors **represents all types** (`TauCeti.RepresentsAllTypes`) if each type is represented by
one of its elements. Since `τ` and `-τ` are represented by the same vectors, types are in effect
taken up to sign. The condition `Σ |aᵢ| ≥ 2` excludes `0` and the vectors `±eᵢ`, which would
otherwise represent every type they are compatible with.

The notion depends only on the coordinates the vectors use: if every vector of `A` vanishes off
the range of an injection `f : κ → ι`, then `A` represents all `ι`-types exactly when its
restriction along `f` represents all `κ`-types (`TauCeti.representsAllTypes_comp_iff`).

The main result is the **basis lemma** of Gordon–Luecke: a set `A` representing all types either
contains `|ι|` vectors that are linearly independent over `ℚ`, or has a subset representing all
types on which some coordinate vanishes (`TauCeti.linearIndependent_or_exists_coord_eq_zero`).
The proof is that a nonzero vector `y` orthogonal to `A` forces every representative of a type
agreeing with the signs of `y` on the support of `y` to vanish there. Consequently a minimal set
representing all types contains a linearly independent family indexed by the coordinates its
vectors use (`TauCeti.exists_linearIndependent_of_minimal_representsAllTypes`). These are the
algebraic inputs, together with Parry's theorem that all types implies torsion, from which a set
of faces representing all types produces a summand with finite nonzero first homology.

## Main definitions

* `TauCeti.RepresentsType a τ`: the integer vector `a` represents the type `τ`.
* `TauCeti.RepresentsAllTypes A`: every type is represented by an element of `A`.

## Main results

* `TauCeti.representsType_iff_sign`: the formulation through the signs of the coordinates.
* `TauCeti.representsType_neg_right`, `TauCeti.representsType_neg_left`: `a` represents `τ`
  exactly when it represents `-τ`, and exactly when `-a` represents `τ`.
* `TauCeti.representsAllTypes_comp_iff`: representing all types depends only on the coordinates
  used.
* `TauCeti.representsAllTypes_singleton_single`: `{k eᵢ}` represents all types when `|k| ≥ 2`.
* `TauCeti.linearIndependent_or_exists_coord_eq_zero`: the basis lemma.
* `TauCeti.exists_linearIndependent_of_minimal_representsAllTypes`: a minimal set representing
  all types contains a linearly independent family indexed by the coordinates it uses.

## References

* C. McA. Gordon and J. Luecke, *Reducible manifolds and Dehn surgery*, Topology 35 (1996),
  385–409, Lemma 4.4.
* C. McA. Gordon, *Combinatorial methods in Dehn surgery*, in *Lectures at KNOTS '96*, World
  Scientific (1997), §3 (the definitions, and Lemma 3.2).
* W. Parry, *All types implies torsion*, Proc. Amer. Math. Soc. 110 (1990), 871–875.
-/

public section

open Finset

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An integer vector `a : ι → ℤ` **represents** the type `τ : ι → ℤˣ` if `Σ |aᵢ| ≥ 2` and `a`
lies in the closed orthant of `τ` or of `-τ`: for some global sign `η`, `0 ≤ η τᵢ aᵢ` for every
coordinate `i`. Equivalently every nonzero coordinate has sign `η τᵢ`
(`TauCeti.representsType_iff_sign`). -/
def RepresentsType (a : ι → ℤ) (τ : ι → ℤˣ) : Prop :=
  2 ≤ ∑ i, |a i| ∧ ∃ η : ℤˣ, ∀ i, 0 ≤ ((η * τ i : ℤˣ) : ℤ) * a i

/-- A set `A` of integer vectors **represents all types** if every type `τ : ι → ℤˣ` is
represented (`TauCeti.RepresentsType`) by some element of `A`. -/
def RepresentsAllTypes (A : Set (ι → ℤ)) : Prop :=
  ∀ τ : ι → ℤˣ, ∃ a ∈ A, RepresentsType a τ

/-- A vector representing a type has `Σ |aᵢ| ≥ 2`. -/
theorem RepresentsType.two_le_sum_abs {a : ι → ℤ} {τ : ι → ℤˣ} (h : RepresentsType a τ) :
    2 ≤ ∑ i, |a i| :=
  h.1

/-- The zero vector represents no type. -/
theorem RepresentsType.ne_zero {a : ι → ℤ} {τ : ι → ℤˣ} (h : RepresentsType a τ) : a ≠ 0 := by
  rintro rfl
  have := h.two_le_sum_abs
  simp at this

/-- For a unit `u` of `ℤ` and a nonzero integer `x`, `sign x = u` exactly when `0 ≤ u x`. -/
private theorem sign_eq_units_iff {u : ℤˣ} {x : ℤ} (hx : x ≠ 0) :
    Int.sign x = (u : ℤ) ↔ 0 ≤ (u : ℤ) * x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases lt_or_gt_of_ne hx with h | h <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, h.le, h.not_ge]

/-- `a` represents `τ` exactly when `Σ |aᵢ| ≥ 2` and, for some global sign `η`, every nonzero
coordinate `aᵢ` has sign `η τᵢ`. -/
theorem representsType_iff_sign {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType a τ ↔
      2 ≤ ∑ i, |a i| ∧ ∃ η : ℤˣ, ∀ i, a i ≠ 0 → Int.sign (a i) = ((η * τ i : ℤˣ) : ℤ) := by
  refine and_congr Iff.rfl (exists_congr fun η ↦ forall_congr' fun i ↦ ?_)
  by_cases hi : a i = 0
  · simp [hi]
  · simp only [ne_eq, hi, not_false_eq_true, forall_const]
    rw [sign_eq_units_iff hi]

/-- A vector represents `-τ` exactly when it represents `τ`: types matter only up to sign. -/
@[simp]
theorem representsType_neg_right {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType a (-τ) ↔ RepresentsType a τ := by
  refine and_congr Iff.rfl ⟨fun ⟨η, h⟩ ↦ ⟨-η, fun i ↦ ?_⟩, fun ⟨η, h⟩ ↦ ⟨-η, fun i ↦ ?_⟩⟩
  · simpa using h i
  · simpa using h i

/-- `-a` represents `τ` exactly when `a` does. -/
@[simp]
theorem representsType_neg_left {a : ι → ℤ} {τ : ι → ℤˣ} :
    RepresentsType (-a) τ ↔ RepresentsType a τ := by
  refine and_congr (by simp) ⟨fun ⟨η, h⟩ ↦ ⟨-η, fun i ↦ ?_⟩, fun ⟨η, h⟩ ↦ ⟨-η, fun i ↦ ?_⟩⟩
  · simpa using h i
  · simpa using h i

/-- A superset of a set representing all types represents all types. -/
theorem RepresentsAllTypes.mono {A B : Set (ι → ℤ)} (hA : RepresentsAllTypes A) (hAB : A ⊆ B) :
    RepresentsAllTypes B := fun τ ↦
  let ⟨a, ha, h⟩ := hA τ
  ⟨a, hAB ha, h⟩

/-- With no coordinates there is no type to represent but the empty one, and no vector
represents it. -/
theorem not_representsAllTypes_of_isEmpty [IsEmpty ι] (A : Set (ι → ℤ)) :
    ¬ RepresentsAllTypes A := fun h ↦ by
  obtain ⟨a, -, ha⟩ := h isEmptyElim
  simpa using ha.two_le_sum_abs

/-- If `|k| ≥ 2`, the single vector `k eᵢ` represents all types. -/
theorem representsAllTypes_singleton_single [DecidableEq ι] (i : ι) {k : ℤ} (hk : 2 ≤ |k|) :
    RepresentsAllTypes {Pi.single i k} := by
  intro τ
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj]]
    simpa using hk
  rcases le_total 0 k with h | h
  · refine ⟨τ i, fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa [Int.units_mul_self] using h
    · simp [hj]
  · refine ⟨-τ i, fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa [Int.units_mul_self] using h
    · simp [hj]

/-! ### Representing types depends only on the coordinates used -/

/-- If `a` vanishes off the range of an injection `f : κ → ι`, then `a` represents `τ` exactly when
its restriction `a ∘ f` represents `τ ∘ f`. -/
theorem representsType_comp_iff {f : κ → ι} (hf : f.Injective) {a : ι → ℤ}
    (ha : ∀ i ∉ Set.range f, a i = 0) (τ : ι → ℤˣ) :
    RepresentsType (a ∘ f) (τ ∘ f) ↔ RepresentsType a τ := by
  have hsum : ∑ k, |a (f k)| = ∑ i, |a i| :=
    Fintype.sum_of_injective f hf _ _ (fun i hi ↦ by simp [ha i hi]) fun _ ↦ rfl
  refine and_congr (by simp [hsum]) (exists_congr fun η ↦ ⟨fun h i ↦ ?_, fun h k ↦ h (f k)⟩)
  by_cases hi : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hi
    exact h k
  · simp [ha i hi]

/-- If every vector of `A` vanishes off the range of an injection `f : κ → ι`, then `A` represents
all `ι`-types exactly when its restriction along `f` represents all `κ`-types. In particular adding
coordinates on which all vectors vanish does not change whether a set represents all types. -/
theorem representsAllTypes_comp_iff {f : κ → ι} (hf : f.Injective) {A : Set (ι → ℤ)}
    (hA : ∀ a ∈ A, ∀ i ∉ Set.range f, a i = 0) :
    RepresentsAllTypes ((· ∘ f) '' A) ↔ RepresentsAllTypes A := by
  refine ⟨fun h τ ↦ ?_, fun h σ ↦ ?_⟩
  · obtain ⟨-, ⟨a, ha, rfl⟩, hτ⟩ := h (τ ∘ f)
    exact ⟨a, ha, (representsType_comp_iff hf (hA a ha) τ).1 hτ⟩
  · obtain ⟨a, ha, hσ⟩ := h (Function.extend f σ 1)
    refine ⟨a ∘ f, ⟨a, ha, rfl⟩, ?_⟩
    rw [← Function.extend_comp hf σ 1]
    exact (representsType_comp_iff hf (hA a ha) _).2 hσ

/-! ### The basis lemma -/

/-- If `y : ι → ℚ` is orthogonal to `a`, and `a` lies in the closed orthant of `η τ` where `τ`
has the signs of `y` on the support of `y`, then `a` vanishes on the support of `y`. -/
private theorem eq_zero_of_sum_mul_eq_zero {y : ι → ℚ} {a : ι → ℤ} {τ : ι → ℤˣ} {η : ℤˣ}
    (hy : ∑ i, y i * a i = 0) (hτ : ∀ i, y i ≠ 0 → 0 < ((τ i : ℤ) : ℚ) * y i)
    (ha : ∀ i, 0 ≤ ((η * τ i : ℤˣ) : ℤ) * a i) {i : ι} (hi : y i ≠ 0) : a i = 0 := by
  -- The terms `η yⱼ aⱼ` are nonnegative and sum to zero, so each of them vanishes.
  have hnonneg : ∀ j, 0 ≤ ((η : ℤ) : ℚ) * (y j * a j) := fun j ↦ by
    by_cases hj : y j = 0
    · simp [hj]
    have h1 := hτ j hj
    have h2 : (0 : ℚ) ≤ ((η : ℤ) : ℚ) * ((τ j : ℤ) : ℚ) * a j := by exact_mod_cast ha j
    have hsq : ((τ j : ℤ) : ℚ) * ((τ j : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (τ j) with h | h <;> simp [h]
    calc (0 : ℚ) ≤ (((η : ℤ) : ℚ) * ((τ j : ℤ) : ℚ) * a j) * (((τ j : ℤ) : ℚ) * y j) :=
          mul_nonneg h2 h1.le
      _ = ((η : ℤ) : ℚ) * (y j * a j) * (((τ j : ℤ) : ℚ) * ((τ j : ℤ) : ℚ)) := by ring
      _ = ((η : ℤ) : ℚ) * (y j * a j) := by rw [hsq, mul_one]
  have hsum : ∑ j, ((η : ℤ) : ℚ) * (y j * a j) = 0 := by rw [← mul_sum, hy, mul_zero]
  have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).1 hsum i (mem_univ i)
  have hη : ((η : ℤ) : ℚ) ≠ 0 := by exact_mod_cast η.ne_zero
  exact_mod_cast (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hη)).resolve_left hi

/-- If a set `A` representing all types is orthogonal to a vector `y : ι → ℚ`, then for every
coordinate `k` in the support of `y`, the vectors of `A` vanishing at `k` still represent all
types. -/
theorem RepresentsAllTypes.sep_apply_eq_zero {A : Set (ι → ℤ)}
    (hA : RepresentsAllTypes A) {y : ι → ℚ} (hy : ∀ a ∈ A, ∑ i, y i * a i = 0) {k : ι}
    (hk : y k ≠ 0) : RepresentsAllTypes {a ∈ A | a k = 0} := by
  classical
  intro τ
  -- Replace `τ` by the type `τ'` with the signs of `y` on the support of `y`.
  set τ' : ι → ℤˣ := fun i ↦ if y i = 0 then τ i else if 0 < y i then 1 else -1 with hτ'
  have hτ'y : ∀ i, y i ≠ 0 → 0 < ((τ' i : ℤ) : ℚ) * y i := fun i hi ↦ by
    rcases lt_or_gt_of_ne hi with h | h
    · simp [hτ', hi, h.not_gt, h]
    · simp [hτ', hi, h]
  obtain ⟨a, haA, h2, η, hη⟩ := hA τ'
  have hzero : ∀ i, y i ≠ 0 → a i = 0 := fun i hi ↦
    eq_zero_of_sum_mul_eq_zero (hy a haA) hτ'y hη hi
  refine ⟨a, ⟨haA, hzero k hk⟩, h2, η, fun i ↦ ?_⟩
  by_cases hi : y i = 0
  · simpa [hτ', hi] using hη i
  · simp [hzero i hi]

omit [Fintype ι] in
/-- If a set of integer vectors spans `ℚ^ι` over `ℚ`, it contains `|ι|` linearly independent
vectors, indexed by `ι`. -/
private theorem exists_linearIndependent_of_span_eq_top [Finite ι] {A : Set (ι → ℤ)}
    (hA : Submodule.span ℚ ((fun a i ↦ (a i : ℚ)) '' A) = ⊤) :
    ∃ v : ι → ι → ℤ, (∀ i, v i ∈ A) ∧ LinearIndependent ℚ (fun i j ↦ (v i j : ℚ)) := by
  let b := Module.Basis.ofSpan hA.ge
  have hb : ∀ x, ∃ a ∈ A, (fun i ↦ (a i : ℚ)) = b x := fun x ↦
    Module.Basis.ofSpan_subset hA.ge (Set.mem_range_self x)
  choose w hwA hw using hb
  let e := (Pi.basisFun ℚ ι).indexEquiv b
  refine ⟨fun i ↦ w (e i), fun i ↦ hwA _, ?_⟩
  have : (fun i j ↦ (w (e i) j : ℚ)) = b ∘ e := funext fun i ↦ hw (e i)
  rw [this]
  exact b.linearIndependent.comp e e.injective

/-- **The basis lemma** (Gordon–Luecke, *Reducible manifolds and Dehn surgery*, Lemma 4.4): a set
`A ⊆ ℤ^ι` representing all types either contains `|ι|` vectors linearly independent over `ℚ`, or
has a subset `A₁` representing all types on which some coordinate vanishes. -/
theorem linearIndependent_or_exists_coord_eq_zero {A : Set (ι → ℤ)} (hA : RepresentsAllTypes A) :
    (∃ v : ι → ι → ℤ, (∀ i, v i ∈ A) ∧ LinearIndependent ℚ (fun i j ↦ (v i j : ℚ))) ∨
      ∃ A₁ ⊆ A, RepresentsAllTypes A₁ ∧ ∃ i, ∀ a ∈ A₁, a i = 0 := by
  classical
  set V := Submodule.span ℚ ((fun a i ↦ (a i : ℚ)) '' A)
  rcases eq_or_lt_of_le (le_top : V ≤ ⊤) with hV | hV
  · exact .inl (exists_linearIndependent_of_span_eq_top hV)
  -- Otherwise a nonzero functional `x ↦ Σ yᵢ xᵢ` vanishes on `A`.
  obtain ⟨f, hf0, hVf⟩ := V.exists_le_ker_of_lt_top hV
  set y : ι → ℚ := fun i ↦ f fun j ↦ if i = j then 1 else 0
  have hy : ∀ a ∈ A, ∑ i, y i * a i = 0 := fun a ha ↦ by
    have := hVf (Submodule.subset_span ⟨a, ha, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [y, mul_comm] using this
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
    by_contra! h
    refine hf0 (LinearMap.ext fun x ↦ ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [y, h]
  exact .inr ⟨_, Set.sep_subset A _, hA.sep_apply_eq_zero hy hk, k,
    fun a ha ↦ ha.2⟩

/-- A minimal set `A ⊆ ℤ^ι` representing all types contains a family of vectors, linearly
independent over `ℚ`, indexed by the coordinates `i` used by `A` (those with `aᵢ ≠ 0` for some
`a ∈ A`). This is Gordon's Lemma 3.2 (*Combinatorial methods in Dehn surgery*), which phrases it
as `A` containing a basis of the coordinate subspace `ℚ^{c(A)}` of the coordinates used. -/
theorem exists_linearIndependent_of_minimal_representsAllTypes {A : Set (ι → ℤ)}
    (hA : Minimal RepresentsAllTypes A) :
    ∃ v : {i // ∃ a ∈ A, a i ≠ 0} → ι → ℤ,
      (∀ i, v i ∈ A) ∧ LinearIndependent ℚ (fun i j ↦ (v i j : ℚ)) := by
  classical
  set f : {i // ∃ a ∈ A, a i ≠ 0} → ι := Subtype.val
  have hf : f.Injective := Subtype.val_injective
  have hvan : ∀ B ⊆ A, ∀ a ∈ B, ∀ i ∉ Set.range f, a i = 0 := fun B hB a ha i hi ↦ by
    by_contra h
    exact hi ⟨⟨i, a, hB ha, h⟩, rfl⟩
  have hres := (representsAllTypes_comp_iff hf (hvan A le_rfl)).2 hA.prop
  rcases linearIndependent_or_exists_coord_eq_zero hres with ⟨v, hvA, hv⟩ | ⟨A₁, hA₁, h₁, k, hk⟩
  · -- Lift each restricted vector to a vector of `A`; restriction is linear, so the lifts are
    -- linearly independent.
    choose w hwA hw using hvA
    refine ⟨w, hwA, LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ f) ?_⟩
    convert hv using 2 with i
    ext j
    simp [LinearMap.funLeft, ← hw i]
  · -- The vectors of `A` whose restriction lies in `A₁` represent all types, so by minimality
    -- they are all of `A`; then the used coordinate `k` vanishes on `A`, a contradiction.
    set B := {a ∈ A | a ∘ f ∈ A₁}
    have hBA : B ⊆ A := Set.sep_subset A _
    have hB : (· ∘ f) '' B = A₁ := by
      refine Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha ↦ ha.2) fun x hx ↦ ?_
      obtain ⟨a, ha, rfl⟩ := hA₁ hx
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
    have hBrep : RepresentsAllTypes B :=
      (representsAllTypes_comp_iff hf (hvan B hBA)).1 (hB ▸ h₁)
    obtain ⟨a, ha, hak⟩ := k.property
    exact absurd (hk _ (hA.le_of_le hBrep hBA ha).2) hak

end TauCeti
