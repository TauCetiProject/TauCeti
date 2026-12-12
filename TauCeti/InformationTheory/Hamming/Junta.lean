/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Logic.Function.DependsOn

/-!
# Juntas: functions of few coordinates

A function on the words `ι → α` is a *`t`-junta* when it depends on at most `t` coordinates, that
is when it is `DependsOn` some set `S` of at most `t` coordinates. `TauCeti.juntaSpan R t` is the
span of the `t`-juntas with values in a semiring `R`. These spaces filter the
functions on the words: `juntaSpan R 0` is the constants, `juntaSpan R t` is every function once
`t` reaches the word length, and, for commutative `R`, the product of an `s`-junta and a
`t`-junta lies in `juntaSpan R (s + t)`. For a finite alphabet the filtration is multiplicative on
the nose, `juntaSpan R (s + t) = juntaSpan R s * juntaSpan R t`.

For a finite alphabet, a function depends on the coordinates in `S` exactly when it is a
combination of the indicators of the cylinders `{x | ∀ i ∈ S, x i = u i}`, and as soon as there
are at least `t` coordinates, `juntaSpan R t` is spanned by the indicators of the cylinders over
exactly `t` coordinates.

The real spaces `juntaSpan ℝ t` describe the eigenspaces of the Hamming association scheme: in
its standard order of primitive idempotents `E_0, …, E_n`, the column space of `E_0 + ⋯ + E_t` is
`juntaSpan ℝ t` (Godsil, §4.4). That identification is not proved in this file. Granted it, the
pairing of a set of words with the cylinder indicators over `t` coordinates is what identifies
Delsarte's `t`-designs in the Hamming scheme with the orthogonal arrays of strength `t`
(Martin–Tanaka, Example 5.2), and the product formula is what makes the scheme cometric.

## Main definitions

* `TauCeti.juntaSpan R t`: the span of the functions on words depending on at most `t`
  coordinates.

## Main results

* `TauCeti.dependsOn_cylinder_indicator_const`: the indicator of a cylinder over `S` depends on
  `S`.
* `TauCeti.dependsOn_iff_mem_span_indicator`: over a finite alphabet, a function depends on `S`
  exactly when it lies in the span of the indicators of the cylinders over `S`.
* `TauCeti.juntaSpan_eq_span_indicator`, `TauCeti.juntaSpan_eq_span_indicator_of_le_card`:
  `juntaSpan R t` is spanned by the cylinder indicators over at most `t` coordinates, and over
  exactly `t` coordinates when there are at least `t` of them.
* `TauCeti.juntaSpan_zero`, `TauCeti.juntaSpan_eq_top`: the `0`-juntas are the constants, and
  `juntaSpan R t` is everything once `t` is at least the word length.
* `TauCeti.juntaSpan_mul_juntaSpan_le`, `TauCeti.juntaSpan_add`: products of juntas, and the
  equality `juntaSpan R (s + t) = juntaSpan R s * juntaSpan R t` for a finite alphabet.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, for the
  terminology of juntas.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, Example 5.2.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §4.4.
-/

public section

open Finset Function

namespace TauCeti

variable {ι α : Type*}

/-- The indicator, with constant value `c`, of the cylinder of words agreeing with `u` on `S`
depends only on the coordinates in `S`. -/
theorem dependsOn_cylinder_indicator_const {M : Type*} [Zero M] (S : Set ι) (u : ι → α) (c : M) :
    DependsOn ({x | ∀ i ∈ S, x i = u i}.indicator fun _ ↦ c) S := fun x y hxy ↦ by
  have hmem : (∀ i ∈ S, x i = u i) ↔ ∀ i ∈ S, y i = u i :=
    forall₂_congr fun i hi ↦ by rw [hxy i hi]
  by_cases hx : ∀ i ∈ S, x i = u i
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.2 hx)]

section Semiring

variable (R : Type*) [Semiring R]

/-- The span of the `R`-valued functions on the words `ι → α` that depend on at most `t`
coordinates. -/
def juntaSpan (t : ℕ) : Submodule R ((ι → α) → R) :=
  Submodule.span R {f | ∃ S : Finset ι, #S ≤ t ∧ DependsOn f S}

variable {R}

/-- `juntaSpan R t` is the span of the functions depending on a set of at most `t` coordinates. -/
theorem juntaSpan_def (t : ℕ) :
    juntaSpan R t = Submodule.span R {f : (ι → α) → R | ∃ S : Finset ι, #S ≤ t ∧ DependsOn f S} :=
  (rfl)

/-- A function that depends on a set of at most `t` coordinates lies in `juntaSpan R t`. -/
theorem mem_juntaSpan_of_dependsOn {t : ℕ} {f : (ι → α) → R} {S : Finset ι}
    (hf : DependsOn f S) (hS : #S ≤ t) : f ∈ juntaSpan R t :=
  Submodule.subset_span ⟨S, hS, hf⟩

/-- `juntaSpan R t` lies in a submodule exactly when every function depending on a set of at most
`t` coordinates does. -/
theorem juntaSpan_le_iff {t : ℕ} {p : Submodule R ((ι → α) → R)} :
    juntaSpan R t ≤ p ↔ ∀ (f : (ι → α) → R) (S : Finset ι), DependsOn f S → #S ≤ t → f ∈ p := by
  rw [juntaSpan_def, Submodule.span_le]
  exact ⟨fun h f S hf hS ↦ h ⟨S, hS, hf⟩, fun h _ ⟨S, hS, hf⟩ ↦ h _ S hf hS⟩

/-- The spaces of juntas increase with the number of coordinates allowed. -/
theorem juntaSpan_mono : Monotone (juntaSpan R (ι := ι) (α := α)) := fun _ _ hst ↦
  juntaSpan_le_iff.2 fun _ _ hf hS ↦ mem_juntaSpan_of_dependsOn hf (hS.trans hst)

/-- Over a finite alphabet, a function on words depends on the coordinates in `S` exactly when it
is a linear combination of the indicators of the cylinders `{x | ∀ i ∈ S, x i = u i}`. -/
theorem dependsOn_iff_mem_span_indicator [Finite α] {f : (ι → α) → R} {S : Finset ι} :
    DependsOn f S ↔ f ∈ Submodule.span R
      (Set.range fun u : ι → α ↦ {x | ∀ i ∈ S, x i = u i}.indicator 1) := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rcases isEmpty_or_nonempty (ι → α) with hX | hX
    · rw [Subsingleton.elim f 0]
      exact zero_mem _
    obtain ⟨z⟩ := hX
    have := Fintype.ofFinite α
    -- Extend a pattern `p` on `S` to a word by the letters of `z` off `S`.
    let w (p : S → α) : ι → α := fun i ↦ if h : i ∈ S then p ⟨i, h⟩ else z i
    have hw (p : S → α) (x : ι → α) : (∀ i ∈ S, x i = w p i) ↔ S.restrict x = p := by
      simp only [funext_iff, Subtype.forall, Finset.restrict, w]
      exact forall₂_congr fun i hi ↦ by simp only [hi, dite_true]
    have hf_eq : f = ∑ p : S → α, f (w p) • {x | ∀ i ∈ S, x i = w p i}.indicator 1 := by
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single (S.restrict x)]
      · rw [Pi.smul_apply, Set.indicator_of_mem ((hw _ x).2 rfl), Pi.one_apply, smul_eq_mul,
          mul_one]
        exact hf fun i hi ↦ (hw _ x).2 rfl i hi
      · intro p _ hp
        rw [Pi.smul_apply, Set.indicator_of_notMem fun h ↦ hp ((hw p x).1 h).symm, smul_zero]
      · exact fun h ↦ absurd (mem_univ _) h
    rw [hf_eq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w p, rfl⟩)
  · -- The functions depending on `S` form a submodule containing the cylinder indicators.
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, rfl⟩ := hg
      exact dependsOn_cylinder_indicator_const _ u 1
    | zero => exact fun _ _ _ ↦ rfl
    | add g h _ _ hg hh => simpa using hg.add hh
    | smul c g _ hg => exact hg.smul c

/-- Over a finite alphabet, `juntaSpan R t` is spanned by the indicators of the cylinders over at
most `t` coordinates. -/
theorem juntaSpan_eq_span_indicator [Finite α] (t : ℕ) :
    juntaSpan R t = Submodule.span R
      {g | ∃ S : Finset ι, #S ≤ t ∧ ∃ u : ι → α, {x | ∀ i ∈ S, x i = u i}.indicator 1 = g} := by
  refine le_antisymm (juntaSpan_le_iff.2 fun f S hf hS ↦ ?_) (Submodule.span_le.2 ?_)
  · refine Submodule.span_mono ?_ (dependsOn_iff_mem_span_indicator.1 hf)
    rintro _ ⟨u, rfl⟩
    exact ⟨S, hS, u, rfl⟩
  · rintro _ ⟨S, hS, u, rfl⟩
    exact mem_juntaSpan_of_dependsOn (dependsOn_cylinder_indicator_const _ u 1) hS

/-- Over a finite alphabet, and when there are at least `t` coordinates, `juntaSpan R t` is spanned
by the indicators of the cylinders over exactly `t` coordinates. -/
theorem juntaSpan_eq_span_indicator_of_le_card [Finite α] {t : ℕ} (ht : t ≤ ENat.card ι) :
    juntaSpan R t = Submodule.span R
      {g | ∃ S : Finset ι, #S = t ∧ ∃ u : ι → α, {x | ∀ i ∈ S, x i = u i}.indicator 1 = g} := by
  refine le_antisymm (juntaSpan_le_iff.2 fun f S hf hS ↦ ?_) (Submodule.span_le.2 ?_)
  · -- Enlarge `S` to a set `T` of exactly `t` coordinates.
    obtain ⟨T, hST, hT⟩ : ∃ T, S ⊆ T ∧ #T = t := by
      rcases finite_or_infinite ι with hι | hι
      · have := Fintype.ofFinite ι
        rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at ht
        exact Finset.exists_superset_card_eq hS ht
      · exact Infinite.exists_superset_card_eq S t hS
    refine Submodule.span_mono ?_ (dependsOn_iff_mem_span_indicator.1 (hf.mono (by simpa)))
    rintro _ ⟨u, rfl⟩
    exact ⟨T, hT, u, rfl⟩
  · rintro _ ⟨S, hS, u, rfl⟩
    exact mem_juntaSpan_of_dependsOn (dependsOn_cylinder_indicator_const _ u 1) hS.le

/-- Every function on words of length at most `t` lies in `juntaSpan R t`. -/
theorem juntaSpan_eq_top [Fintype ι] {t : ℕ} (ht : Fintype.card ι ≤ t) :
    juntaSpan R (ι := ι) (α := α) t = ⊤ :=
  eq_top_iff.2 fun f _ ↦
    mem_juntaSpan_of_dependsOn (S := univ) (by simpa using dependsOn_univ f)
      (by rwa [card_univ])

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The functions depending on no coordinate are the constants. -/
@[simp]
theorem juntaSpan_zero : juntaSpan R (ι := ι) (α := α) 0 = 1 := by
  refine le_antisymm (juntaSpan_le_iff.2 fun f S hf hS ↦ ?_) (Submodule.one_le.2 ?_)
  · rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS), coe_empty] at hf
    rw [Submodule.mem_one]
    rcases isEmpty_or_nonempty (ι → α) with hX | hX
    · exact ⟨0, Subsingleton.elim _ _⟩
    · obtain ⟨z⟩ := hX
      exact ⟨f z, funext fun x ↦ hf.empty z x⟩
  · exact mem_juntaSpan_of_dependsOn (S := ∅) (fun _ _ _ ↦ rfl) le_rfl

/-- The product of the submodules `juntaSpan R s` and `juntaSpan R t` lies in
`juntaSpan R (s + t)`. -/
theorem juntaSpan_mul_juntaSpan_le (s t : ℕ) :
    juntaSpan R (ι := ι) (α := α) s * juntaSpan R t ≤ juntaSpan R (s + t) := by
  classical
  rw [juntaSpan_def s, juntaSpan_def t, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨f, ⟨S, hS, hf⟩, g, ⟨T, hT, hg⟩, rfl⟩
  refine mem_juntaSpan_of_dependsOn (S := S ∪ T) ?_
    ((card_union_le S T).trans (Nat.add_le_add hS hT))
  rw [coe_union]
  exact hf.mul hg

/-- The product of an element of `juntaSpan R s` and one of `juntaSpan R t` lies in
`juntaSpan R (s + t)`. -/
theorem mul_mem_juntaSpan {s t : ℕ} {f g : (ι → α) → R} (hf : f ∈ juntaSpan R s)
    (hg : g ∈ juntaSpan R t) : f * g ∈ juntaSpan R (s + t) :=
  juntaSpan_mul_juntaSpan_le s t (Submodule.mul_mem_mul hf hg)

/-- Over a finite alphabet, `juntaSpan R (s + t)` is the product of `juntaSpan R s` and
`juntaSpan R t`, i.e. it is spanned by the products of an `s`-junta and a `t`-junta. -/
theorem juntaSpan_add [Finite α] (s t : ℕ) :
    juntaSpan R (ι := ι) (α := α) (s + t) = juntaSpan R s * juntaSpan R t := by
  classical
  refine le_antisymm ?_ (juntaSpan_mul_juntaSpan_le s t)
  rw [juntaSpan_eq_span_indicator, Submodule.span_le]
  rintro _ ⟨S, hS, u, rfl⟩
  -- Split `S` into a part `A` of at most `s` coordinates and the rest, of at most `t`.
  obtain ⟨A, hAS, hA⟩ := Finset.exists_subset_card_eq (min_le_right s #S)
  have hcyl : {x : ι → α | ∀ i ∈ S, x i = u i}.indicator (1 : (ι → α) → R) =
      {x | ∀ i ∈ A, x i = u i}.indicator 1 * {x | ∀ i ∈ S \ A, x i = u i}.indicator 1 := by
    rw [← Set.inter_indicator_one, ← Set.ofPred_and]
    simp only [← Finset.forall_mem_union, Finset.union_sdiff_of_subset hAS]
  rw [hcyl]
  refine Submodule.mul_mem_mul
    (mem_juntaSpan_of_dependsOn (dependsOn_cylinder_indicator_const _ u 1) ?_)
    (mem_juntaSpan_of_dependsOn (dependsOn_cylinder_indicator_const _ u 1) ?_)
  · exact hA.trans_le (min_le_left _ _)
  · rw [card_sdiff_of_subset hAS]
    omega

end CommSemiring

end TauCeti
