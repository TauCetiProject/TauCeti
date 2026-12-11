/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Descending a span from an algebra to its ring of scalars

Let `A` be an algebra over a commutative ring `R`, let `b` be a family in an `A`-module `M` that is
linearly independent over `A`, let `L` be the `R`-span of `b`, and let `V ≤ L` be an `R`-submodule.
Enlarging the coefficients of `V` from `R` to `A` can only add elements outside `L`, provided
`R · 1` is a direct summand of `A`, that is, provided some `R`-linear map `t : A → R` has
`t 1 = 1`: `Submodule.span A V ∩ L = V` (`TauCeti.mem_of_mem_span_of_mem_span_range`).

The map `t` is applied to coordinates: on the `A`-span of `b` it sends `∑ aᵢ bᵢ` to `∑ t(aᵢ) bᵢ`;
this fixes `L` pointwise and carries `a • v` to `t(a) • v` for `v ∈ L`. Without such a retraction
the conclusion fails, as `R = ℤ`, `A = ℤ[1/2]`, `V = 2L` shows.

The standard source of a retraction is a power basis: the coordinate along `gen ^ 0 = 1` is one
(`PowerBasis.exists_linearMap_apply_one`). In particular it applies to `R = ℤ` and `A = ℤ[ζ]` for
a root of unity `ζ` in a field of characteristic zero, through `Algebra.adjoin.powerBasis'`. This
is the descent step in Brauer's induction theorem, where a virtual character is first written as a
combination of induced characters with coefficients in `ℤ[ζ]`.

Over a field `R`, a retraction always exists. Applied pointwise to a finite linear combination
in `ι → A`, this shows that a vector with coordinates in `R` lying in the `A`-span of vectors
with coordinates in `R` lies in their `R`-span
(`TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range`). For `R` the algebraic numbers and
`A = ℂ`, applied to the first `q`-expansion coefficients, it writes a modular form with algebraic
coefficients in the span of forms with algebraic coefficients as an algebraic combination of them.

## Main statements

* `TauCeti.mem_of_mem_span_of_mem_span_range`: an `R`-combination of `b` that is an
  `A`-combination of elements of `V` is already in `V`.
* `TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range`: over a field of scalars, a vector
  with coordinates in the scalars is in the span over the scalars of any set of such vectors whose
  span over the algebra contains it.
* `TauCeti.mem_span_range_of_mem_span_range_of_relation_transfer`: descent of membership from
  `Submodule.span A (Set.range n)` to `Submodule.span S (Set.range n)` via an additive map
  `f : A →+ S` with `f 1 = 1` that transfers `A`-linear relations to `S`-linear relations.

## Provenance

`TauCeti.mem_span_range_of_mem_span_range_of_relation_transfer` is adapted and generalized from
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Chapter 10, in
  the proof of Theorem 18, where the case `R = ℤ`, `A = ℤ[ζ]` is argued with a `ℤ`-basis of `A`
  containing `1`.
-/

public section

namespace TauCeti

variable {ι R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] {b : ι → M}

/-- **Descent of a span from `A` to `R`.** Let `b` be linearly independent over the `R`-algebra
`A`, and let `t : A → R` be `R`-linear with `t 1 = 1`. If `V` is an `R`-submodule of the `R`-span
of `b`, then an element of the `R`-span of `b` lying in the `A`-span of `V` already lies in `V`. -/
theorem mem_of_mem_span_of_mem_span_range (hb : LinearIndependent A b) (t : A →ₗ[R] R)
    (ht : t 1 = 1) {V : Submodule R M} (hV : V ≤ Submodule.span R (Set.range b)) {f : M}
    (hf : f ∈ Submodule.span R (Set.range b)) (hfA : f ∈ Submodule.span A (V : Set M)) :
    f ∈ V := by
  have ht_alg (r : R) : t (algebraMap R A r) = r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ht, smul_eq_mul, mul_one]
  -- An element of the `R`-span of `b` has `A`-coordinates in the image of `R`.
  have hL {v : M} (hv : v ∈ Submodule.span R (Set.range b)) : ∃ n : ι →₀ R,
      Finsupp.linearCombination A b (n.mapRange (algebraMap R A) (map_zero _)) = v := by
    obtain ⟨n, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    exact ⟨n, Finsupp.linearCombination_mapRange_algebraMap b n⟩
  -- `P x`: up to an element of `V`, `x` is a combination of `b` whose coefficients `t` kills.
  let P : M → Prop := fun x => ∃ w ∈ V, ∃ c : ι →₀ A,
    (∀ i, t (c i) = 0) ∧ x = w + Finsupp.linearCombination A b c
  have hP_add {x y : M} (hx : P x) (hy : P y) : P (x + y) := by
    obtain ⟨w, hw, c, hc, rfl⟩ := hx
    obtain ⟨w', hw', c', hc', rfl⟩ := hy
    refine ⟨w + w', V.add_mem hw hw', c + c', fun i => by simp [hc, hc'], ?_⟩
    rw [map_add, add_add_add_comm]
  -- For `v ∈ V` with coordinates `n` in `R`, `a • v = t(a) • v + ∑ (a - t(a)) nᵢ bᵢ`.
  have hP_smul (a : A) {v : M} (hv : v ∈ V) : P (a • v) := by
    obtain ⟨n, hn⟩ := hL (hV hv)
    refine ⟨t a • v, V.smul_mem _ hv,
      (a - algebraMap R A (t a)) • n.mapRange (algebraMap R A) (map_zero _), fun i => ?_, ?_⟩
    · simp [← Algebra.commutes, ← Algebra.smul_def, ht_alg]
    · rw [map_smul, hn, sub_smul, algebraMap_smul, add_sub_cancel]
  have hP : ∀ x ∈ Submodule.span A (V : Set M), ∀ a : A, P (a • x) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun a => hP_smul a hx
    | zero => exact fun _ => ⟨0, V.zero_mem, 0, fun _ => by simp, by simp⟩
    | add x y _ _ hx hy => exact fun a => by rw [smul_add]; exact hP_add (hx a) (hy a)
    | smul r x _ hx => exact fun a => by rw [smul_smul]; exact hx (a * r)
  obtain ⟨w, hw, c, hc, hfw⟩ := one_smul A f ▸ hP f hfA 1
  -- `f - w` has coordinates `n` in `R`, which must be the coordinates `c`, killed by `t`.
  obtain ⟨n, hn⟩ := hL (sub_mem hf (hV hw))
  have hcn : n.mapRange (algebraMap R A) (map_zero _) = c :=
    hb.finsuppLinearCombination_injective (by rw [hn, hfw, add_sub_cancel_left])
  have hn0 : n = 0 := by
    ext i
    simpa [← hcn, ht_alg] using hc i
  rw [hfw, ← hcn, hn0, Finsupp.mapRange_zero, map_zero, add_zero]
  exact hw

/-- **Descent of a span of coordinate vectors from an algebra to its field of scalars.** Let `K`
be a field and `L` a nontrivial `K`-algebra, and consider vectors `ι → L`. If a vector whose
coordinates all lie in the image of `K` is in the `L`-span of a set of vectors with the same
property, then it is in their `K`-span. -/
theorem mem_span_of_mem_span_of_forall_apply_mem_range {K L : Type*} [Field K] [Ring L]
    [Nontrivial L] [Algebra K L] {s : Set (ι → L)}
    (hs : ∀ w ∈ s, ∀ i, w i ∈ (algebraMap K L).range) {v : ι → L}
    (hv : ∀ i, v i ∈ (algebraMap K L).range) (h : v ∈ Submodule.span L s) :
    v ∈ Submodule.span K s := by
  classical
  -- over a field, the scalars `K · 1` are a direct summand of `L`
  obtain ⟨t, ht⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  have ht_alg (a : K) : t (algebraMap K L a) = a := LinearMap.congr_fun ht a
  have ht_mul (a : L) (b : K) : t (a * algebraMap K L b) = t a * b := by
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  -- retract the coefficients of a finite linear combination, coordinate by coordinate
  obtain ⟨n, c, w, hw⟩ := Submodule.mem_span_set'.mp h
  refine Submodule.mem_span_set'.mpr ⟨n, t ∘ c, w, ?_⟩
  ext i
  obtain ⟨a, ha⟩ := hv i
  choose b hb using fun j ↦ hs (w j) (w j).property i
  have hi := congrArg t (congrFun hw i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hb, ← ha, map_sum, ht_mul,
    ht_alg] at hi
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, ← hb, Algebra.smul_def,
    ← map_mul, ← map_sum, hi, ha]

/-- Descending membership from `Submodule.span A (Set.range n)` to the `S`-span
`Submodule.span S (Set.range n)` when an additive map `f : A →+ S` with `f 1 = 1` turns
`A`-linear relations among elements of `V` into `S`-linear relations. -/
theorem mem_span_range_of_mem_span_range_of_relation_transfer {S A X ι : Type*} [Ring S] [Ring A]
    [AddCommGroup X] [Module S X] [Module A X] [Fintype ι]
    {V : Set X} {n : ι → X} (hn : ∀ i, n i ∈ V) {f : A →+ S} (hf1 : f 1 = 1)
    (htransfer : ∀ (w : Option ι → X) (c : Option ι → A),
      (∀ o, w o ∈ V) → ∑ o, c o • w o = 0 → ∑ o, f (c o) • w o = 0)
    {x : X} (hxV : x ∈ V) (hx : x ∈ Submodule.span A (Set.range n)) :
    x ∈ Submodule.span S (Set.range n) := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
  have hrel := htransfer (Option.elim · (∑ i, t i • n i) n) (Option.elim · (-1) t)
    (fun o ↦ match o with | none => hxV | some i => hn i) (by simp [Fintype.sum_option])
  refine (Submodule.mem_span_range_iff_exists_fun S).mpr ⟨fun i ↦ f (t i), ?_⟩
  rw [Fintype.sum_option] at hrel; simpa [map_neg, hf1, add_eq_zero_iff_eq_neg'] using hrel

end TauCeti
