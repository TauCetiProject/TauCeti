/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Generating families and the least number of generators

For a finitely generated submodule, its least number of generators is at most `n` exactly
when it has a generating family indexed by `Fin n`; a shorter family can be padded with
zeros.

If `f` is a linear map and `q` a submodule with `q ⊓ ker f` finitely generated, the
`spanFinrank` of `q` is bounded by those of `q ⊓ ker f` and of the image of `q`; for `p ≤ q`
and `f` the quotient map by `p`, these are `p` and the image of `q` in `M ⧸ p`. When `q` is
finitely generated, this bounds its least number of generators: generators of `q ⊓ ker f`
together with lifts of generators of the image generate `q`. For a non-finitely-generated
submodule, `spanFinrank` is defined to be `0`.

## Main results

* `Submodule.notMem_span_erase_of_card_le_spanFinrank`: removing any element from a finset
  of minimum cardinality for its span strictly decreases the span.
* `Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family`: `p.spanFinrank ≤ n` exactly
  when `p` is spanned by a family indexed by `Fin n`.
* `Submodule.spanFinrank_span_list_le_length`: the span of a list needs at most as many
  generators as the list's length.
* `Submodule.spanFinrank_restrictScalars_eq`: restricting scalars along a surjective
  `algebraMap` preserves `spanFinrank`.
* `Submodule.spanFinrank_le_spanFinrank_map_add_spanFinrank_inf_ker`: for a linear map `f` and a
  submodule `q` with `q ⊓ ker f` finitely generated,
  `q.spanFinrank ≤ (q.map f).spanFinrank + (q ⊓ ker f).spanFinrank`.
* `Submodule.spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank`: for `p ≤ q` with `p`
  finitely generated, `q.spanFinrank ≤ (q.map p.mkQ).spanFinrank + p.spanFinrank`.

## References

* The bound through a quotient is the generator-lifting step in the proof of
  [Stacks Project, Lemma 10.106.7](https://stacks.math.columbia.edu/tag/00NU). It is ported from
  T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Bounding/PrincipalQuotientRegular.lean`, and generalizes its
  `Pcf.spanFinrank_maximalIdeal_le_add_one_of_principal_kernel` from a principal kernel and the
  maximal ideal of a local ring to any submodules `p ≤ q` with `p` finitely generated.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- In a generating finset of minimum cardinality for its span, no element belongs to
the span of the remaining elements. -/
theorem notMem_span_erase_of_card_le_spanFinrank [DecidableEq M]
    {s : Finset M} (hc : s.card ≤ (span R (s : Set M)).spanFinrank) {a : M} (ha : a ∈ s) :
    a ∉ span R (s.erase a : Set M) := by
  intro hm
  have heq := span_insert_eq_span hm
  rw [← Finset.coe_insert, Finset.insert_erase ha] at heq
  have hle := spanFinrank_span_le_ncard_of_finite (R := R) (s.erase a).finite_toSet
  rw [← heq, Set.ncard_coe_finset] at hle
  exact (Finset.card_erase_lt_of_mem ha).not_ge (hc.trans hle)

/-- A finitely generated submodule has at most `n` generators exactly when it is spanned
by a family of length `n`. Zero entries may pad a shorter generating family. -/
theorem FG.spanFinrank_le_iff_exists_fin_generating_family {p : Submodule R M}
    (hp : p.FG) (n : ℕ) :
    p.spanFinrank ≤ n ↔ ∃ f : Fin n → M, span R (Set.range f) = p := by
  classical
  refine ⟨fun hn ↦ ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hp.exists_span_finset_card_eq_spanFinrank
    let e : s ↪ Fin n := s.equivFin.toEmbedding.trans (Fin.castLEEmb (hs.trans_le hn))
    refine ⟨Function.extend e Subtype.val 0, le_antisymm (span_le.mpr ?_) (span_mono ?_)⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ a, e a = i
      · obtain ⟨a, rfl⟩ := hi
        rw [e.injective.extend_apply]
        exact subset_span a.property
      · rw [Function.extend_apply' _ _ _ hi]
        exact zero_mem _
    · exact fun x hx ↦ ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ _⟩
  · rintro ⟨f, rfl⟩
    exact (spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans
      (by simpa using Set.ncard_image_le (f := f) (s := Set.univ))

/-- The span of the entries of a list needs at most as many generators as the list has entries. -/
theorem spanFinrank_span_list_le_length (l : List M) :
    (span R {x | x ∈ l}).spanFinrank ≤ l.length := by
  classical
  rw [← List.coe_toFinset]
  exact (spanFinrank_span_le_ncard_of_finite l.toFinset.finite_toSet).trans
    ((Set.ncard_coe_finset _).trans_le l.toFinset_card_le)

section RestrictScalars

variable {R S : Type*} {M : Type u} [CommSemiring R] [Semiring S] [AddCommMonoid M]
  [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Along a surjective `algebraMap R S`, restricting scalars does not change the least number of
generators of an `S`-submodule. -/
theorem spanFinrank_restrictScalars_eq (H : Function.Surjective (algebraMap R S))
    (N : Submodule S M) : (N.restrictScalars R).spanFinrank = N.spanFinrank := by
  rw [spanFinrank, spanFinrank, spanRank_restrictScalars_eq H]

end RestrictScalars

end Submodule

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Generators through a linear map.** For a linear map `f` and a submodule `q` whose
intersection with the kernel of `f` is finitely generated, `q.spanFinrank` is at most the sum of
the `spanFinrank`s of the image `q.map f` and of `q ⊓ ker f`. When `q` is finitely generated, this
is a generator bound: generators of `q ⊓ ker f` and lifts to `q` of generators of the image
generate `q`. For non-finitely-generated `q`, `q.spanFinrank` is defined to be `0`. -/
theorem spanFinrank_le_spanFinrank_map_add_spanFinrank_inf_ker (f : M →ₗ[R] N) {q : Submodule R M}
    (hq : (q ⊓ LinearMap.ker f).FG) :
    q.spanFinrank ≤ (q.map f).spanFinrank + (q ⊓ LinearMap.ker f).spanFinrank := by
  classical
  by_cases hqfg : q.FG
  swap
  · simp [spanFinrank_of_not_fg hqfg]
  obtain ⟨t, ht, htspan⟩ := (hqfg.map f).exists_span_finset_card_eq_spanFinrank
  obtain ⟨s, hs, hsspan⟩ := hq.exists_span_finset_card_eq_spanFinrank
  -- lift every element of the image `q.map f` to an element of `q`
  have hlift (y : N) (hy : y ∈ q.map f) : ∃ x ∈ q, f x = y := mem_map.1 hy
  choose! g hgq hgf using hlift
  have ht' (y : N) (hy : y ∈ t) : y ∈ q.map f := htspan ▸ subset_span hy
  set L := span R (t.image g : Set M)
  have hL : L ≤ q := span_le.2 fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_coe.1 hx |> Finset.mem_image.1
    exact hgq y (ht' y hy)
  have hLmap : L.map f = q.map f := by
    rw [map_span, Finset.coe_image, ← Set.image_comp, ← htspan]
    exact congrArg (span R) (Set.EqOn.image_eq_self (f := f ∘ g) fun y hy ↦ hgf y (ht' y hy))
  -- every `x ∈ q` differs from an element of `L` by an element of `q ⊓ ker f`
  have hqle : q ≤ L ⊔ (q ⊓ LinearMap.ker f) := fun x hx ↦ by
    obtain ⟨z, hz, hzx⟩ := mem_map.1 (hLmap ▸ mem_map_of_mem hx : f x ∈ L.map f)
    exact mem_sup.2 ⟨z, hz, x - z, ⟨sub_mem hx (hL hz), by simp [hzx]⟩, add_sub_cancel _ _⟩
  have hspan : span R (s ∪ t.image g : Finset M) = q := by
    rw [Finset.coe_union, span_union, hsspan, sup_comm]
    exact le_antisymm (sup_le hL inf_le_left) hqle
  calc q.spanFinrank ≤ (s ∪ t.image g).card := hspan ▸
        (spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans_eq
          (Set.ncard_coe_finset _)
    _ ≤ s.card + t.card := (Finset.card_union_le _ _).trans (by grw [Finset.card_image_le])
    _ = _ := by omega

/-- If `p ≤ q` are submodules with `p` finitely generated, then `q.spanFinrank` is at most the
sum of the `spanFinrank`s of `p` and of the image of `q` in `M ⧸ p`. When `q` is finitely
generated, this is a generator bound: generators of `p` and lifts of generators of the image
generate `q`. For non-finitely-generated `q`, `q.spanFinrank` is defined to be `0`. -/
theorem spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank {p q : Submodule R M} (hpq : p ≤ q)
    (hp : p.FG) : q.spanFinrank ≤ (q.map p.mkQ).spanFinrank + p.spanFinrank := by
  have h : q ⊓ LinearMap.ker p.mkQ = p := by rw [ker_mkQ, inf_eq_right.2 hpq]
  have := spanFinrank_le_spanFinrank_map_add_spanFinrank_inf_ker p.mkQ (q := q) (by rwa [h])
  rwa [h] at this

end Submodule

namespace Submodule

open Cardinal

universe u₁ v₁

/-- A union of fewer than `κ` (for infinite `κ`) finitely generated submodules cannot generate a
module whose `spanRank` is at least `κ`. -/
lemma le_mk_of_iSup_fg_eq_top_of_le_spanRank {A : Type u₁} [Ring A] {M : Type v₁}
    [AddCommGroup M] [Module A M] {κ : Cardinal.{v₁}} (hκ : ℵ₀ ≤ κ)
    (hcard : κ ≤ (⊤ : Submodule A M).spanRank) {α : Type v₁} (f : α → Submodule A M)
    (hfg : ∀ a, (f a).FG) (hsup : ⨆ a, f a = ⊤) : κ ≤ #α := by
  by_contra hlt; push Not at hlt
  choose s hs using fun a ↦ (Submodule.fg_def.1 (hfg a))
  let t : Set M := ⋃ a : α, s a
  have hspan : Submodule.span A t = ⊤ := by
    rw [Submodule.span_iUnion, ← hsup]
    exact iSup_congr fun a ↦ (hs a).2
  have ht_lt : #t < κ := by
    by_cases hfin : #α < ℵ₀
    · have : Finite α := mk_lt_aleph0_iff.mp hfin
      have : Finite t := (Set.finite_iUnion fun a ↦ (hs a).1).to_subtype
      exact (mk_lt_aleph0 t).trans_le hκ
    · push Not at hfin
      calc #t ≤ #α * ⨆ a : α, #(s a) := mk_iUnion_le s
        _ ≤ #α * ℵ₀ := mul_le_mul' le_rfl (ciSup_le' fun a ↦
              le_of_lt (by have : Finite (s a) := (hs a).1.to_subtype; exact mk_lt_aleph0 (s a)))
        _ = #α := by rw [mul_eq_max hfin le_rfl, max_eq_left hfin]
        _ < κ := hlt
  exact ((hspan ▸ Submodule.spanRank_span_le_card t).trans_lt ht_lt).not_ge hcard

end Submodule
