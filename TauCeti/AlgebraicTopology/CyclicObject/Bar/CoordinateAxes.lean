/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import TauCeti.Algebra.GroupWithZero.CoordinateAxes
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Weight
import TauCeti.Data.List.Chain

/-!
# The cyclic bar construction of the coordinate axes

Let `Π_ι = {0} ∪ {xᵢⁿ}` be the pointed monoid of the coordinate axes
(`TauCeti.CoordinateAxesMonoid`), with `xᵢ xⱼ = 0` for `i ≠ j`. A tuple `(y₀, …, yₙ)` of nonzero
elements of `Π_ι` spells a word in the letters `ι`, the concatenation of the words of its entries.
The structure maps of the reduced cyclic bar construction `B^cy(Π_ι)` send the tuple to the
basepoint or preserve its word up to rotation. So `B^cy(Π_ι)` is the wedge, over the cyclic words
`ω`, of the cyclic pointed sets `B(ω)` formed by the basepoint and the tuples with cyclic word `ω`.
The part of the empty word is `S⁰`.

The topological Hochschild homology of the coordinate ring `k[xᵢ] / (xᵢ xⱼ : i ≠ j)` splits
accordingly. Let `m` be the length of `ω`. Above degree `m` every simplex of `B(ω)` is degenerate.
If moreover `ω` has no cyclic repetitions, that is, consecutive letters differ and so do the last
and the first, then the entries of a tuple with cyclic word `ω` are `1` or coordinates, so that

* below degree `m - 1` there is only the basepoint;
* in degree `m - 1` the simplices other than the basepoint are the tuples `(x_{v 0}, x_{v 1}, …)`
  for the words `v` which represent `ω`; by the first point all their faces are the basepoint.

So for such a word the nondegenerate simplices of `B(ω)` other than the basepoint lie in the degrees
`m - 1` and `m`.

## Main definitions

* `TauCeti.CoordinateAxesMonoid.tupleWord x`: the word of a tuple.
* `TauCeti.CoordinateAxesMonoid.wordPart ω`: the cyclic pointed set `B(ω)`, with its inclusion
  `TauCeti.CoordinateAxesMonoid.wordPartι ω` into `B^cy(Π_ι)`.
* `TauCeti.CoordinateAxesMonoid.constIsoWordPartNil`: the isomorphism `S⁰ ≅ B(∅)`.

## Main results

* `TauCeti.CoordinateAxesMonoid.isColimitWordPart`: `B^cy(Π_ι)` is the wedge of the `B(ω)`.
* `TauCeti.CoordinateAxesMonoid.subsingleton_wordPart_obj`,
  `TauCeti.CoordinateAxesMonoid.ne_point_iff_exists_eq_mk_X`: the simplices of `B(ω)` in degrees at
  most `m - 1`, for a word `ω` of length `m` without cyclic repetitions.
* `TauCeti.CoordinateAxesMonoid.exists_map_σ_eq`: above degree `m` every simplex is degenerate.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3, Lemmas 6 and 9.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti

namespace CoordinateAxesMonoid

open reducedCyclicBar

variable {ι : Type u} [DecidableEq ι]

/-- The word of a tuple of elements of `Π_ι`: the concatenation of the words of its entries. -/
def tupleWord {n : ℕ} (x : Fin n → CoordinateAxesMonoid ι) : List ι :=
  (List.ofFn fun i ↦ (word (x i)).toList).flatten

/-- The defining formula of `tupleWord`. -/
theorem tupleWord_def {n : ℕ} (x : Fin n → CoordinateAxesMonoid ι) :
    tupleWord x = (List.ofFn fun i ↦ (word (x i)).toList).flatten :=
  (rfl)

/-- The length of the word of a tuple is the sum of the lengths of the words of its entries. -/
theorem length_tupleWord {n : ℕ} (x : Fin n → CoordinateAxesMonoid ι) :
    (tupleWord x).length = ∑ i, (word (x i)).toList.length := by
  simp only [tupleWord_def, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

private theorem toList_sum_ofFn_word {n : ℕ} (x : Fin n → CoordinateAxesMonoid ι) :
    (List.ofFn fun i ↦ word (x i)).sum.toList = tupleWord x := by
  rw [FreeAddMonoid.toList_sum, List.map_ofFn, tupleWord_def, Function.comp_def]

/-- The word of a tuple of coordinates `(x_{v 0}, x_{v 1}, …)` is `v`. -/
@[simp]
theorem tupleWord_X {n : ℕ} (v : Fin n → ι) : tupleWord (fun i ↦ X (v i)) = List.ofFn v := by
  simp only [tupleWord_def, word_X, FreeAddMonoid.toList_of]
  rw [← Function.comp_def (fun i ↦ [i]) v, ← List.map_ofFn, ← List.flatMap_def,
    List.flatMap_singleton']

/-- A tuple of nonzero elements has the empty word exactly when all its entries are `1`. -/
theorem tupleWord_eq_nil_iff {n : ℕ} {x : Fin n → CoordinateAxesMonoid ι} (hx : ∀ i, x i ≠ 0) :
    tupleWord x = [] ↔ ∀ i, x i = 1 := by
  simp only [tupleWord_def, List.flatten_eq_nil_iff, List.forall_mem_ofFn_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← word_eq_zero_iff (hx i), FreeAddMonoid.ext_iff, FreeAddMonoid.toList_zero]

/-- If a tuple of nonzero elements has a word without cyclic repetitions, then its entries are `1`
or coordinates: a higher power `xᵢⁿ` would repeat the letter `i`. -/
theorem eq_one_or_exists_eq_X {n : ℕ} {x : Fin n → CoordinateAxesMonoid ι} (hx : ∀ i, x i ≠ 0)
    (h : (tupleWord x : Cycle ι).Chain (· ≠ ·)) (i : Fin n) : x i = 1 ∨ ∃ j, x i = X j := by
  have hi : (word (x i)).toList.IsChain (· ≠ ·) :=
    (List.isChain_append_self_iff.2 h).left_of_append.infix <|
      tupleWord_def x ▸ List.infix_of_mem_flatten (List.mem_ofFn.2 ⟨i, rfl⟩)
  have hxi := hx i
  induction hxi' : x i with
  | zero => exact absurd hxi' hxi
  | one => exact .inl rfl
  | X_pow_succ j m =>
    rw [hxi', toList_word_X_pow] at hi
    rcases m with _ | m
    · exact .inr ⟨j, by rw [zero_add, pow_one]⟩
    · simp [List.replicate_succ] at hi

/-- At most as many entries of a tuple of nonzero elements are different from `1` as its word has
letters. -/
theorem card_filter_ne_one_le_length_tupleWord {n : ℕ} {x : Fin n → CoordinateAxesMonoid ι}
    (hx : ∀ i, x i ≠ 0) :
    (Finset.univ.filter fun i ↦ x i ≠ 1).card ≤ (tupleWord x).length := by
  rw [length_tupleWord, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact List.length_pos_iff.2 fun h ↦ hi ((word_eq_zero_iff (hx i)).1 (FreeAddMonoid.ext h))
  · exact Nat.zero_le _

/-- If a tuple of nonzero elements has a word without cyclic repetitions, then the length of the
word is the number of entries different from `1`. -/
theorem length_tupleWord_eq_card {n : ℕ} {x : Fin n → CoordinateAxesMonoid ι} (hx : ∀ i, x i ≠ 0)
    (h : (tupleWord x : Cycle ι).Chain (· ≠ ·)) :
    (tupleWord x).length = (Finset.univ.filter fun i ↦ x i ≠ 1).card := by
  rw [length_tupleWord, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_one_or_exists_eq_X hx h i with hi | ⟨j, hj⟩
  · simp [hi]
  · simp [hj]

/-- If a tuple of `n + 2` nonzero elements has a word of length at most `n`, then one of its last
`n + 1` entries is `1`, as at most `n` entries are different from `1`. -/
private theorem exists_succ_eq_one {n : ℕ} {x : Fin (n + 2) → CoordinateAxesMonoid ι}
    (hx : ∀ i, x i ≠ 0) (hn : (tupleWord x).length ≤ n) : ∃ i : Fin (n + 1), x i.succ = 1 := by
  by_contra! h
  have hsub : Finset.univ.map (Fin.succEmb (n + 1)) ⊆ Finset.univ.filter fun i ↦ x i ≠ 1 := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    simpa using h i
  have := ((Finset.card_le_card hsub).trans (card_filter_ne_one_le_length_tupleWord hx)).trans hn
  simp at this

variable (ω : Cycle ι)

/-- The part `B(ω)` of the reduced cyclic bar construction of `Π_ι` for a cyclic word `ω`: the
basepoint and the tuples of nonzero elements with cyclic word `ω`. It is an abbreviation, so that
the lemmas on `Pointed.wedgeSummand` and `Pointed.wedgeSummandι` apply. -/
abbrev wordPart : ConnesCyclicObject Pointed.{u} :=
  traceWeightPart word (t := fun w : FreeAddMonoid ι ↦ (w.toList : Cycle ι))
    FreeAddMonoid.coe_toList_add_comm ω

/-- The inclusion of `B(ω)` into the reduced cyclic bar construction of `Π_ι`. -/
abbrev wordPartι : wordPart ω ⟶ reducedCyclicBar (CoordinateAxesMonoid ι) :=
  traceWeightPartι word (t := fun w : FreeAddMonoid ι ↦ (w.toList : Cycle ι))
    FreeAddMonoid.coe_toList_add_comm ω

variable (ι) in
/-- **The word decomposition.** The reduced cyclic bar construction of `Π_ι` is the coproduct of the
parts `B(ω)` over all cyclic words `ω` in cyclic pointed sets, that is, their wedge. -/
def isColimitWordPart :
    IsColimit (Cofan.mk (reducedCyclicBar (CoordinateAxesMonoid ι)) wordPartι) :=
  isColimitTraceWeightPart word (t := fun w : FreeAddMonoid ι ↦ (w.toList : Cycle ι))
    FreeAddMonoid.coe_toList_add_comm

variable {ω}

/-- A tuple lies in `B(ω)` exactly when it gives the basepoint or has cyclic word `ω`. -/
theorem mk_mem_range_wordPartι_iff {a : CyclicCategory}
    {x : Fin (a.len + 1) → CoordinateAxesMonoid ι} :
    mk x ∈ Set.range ((wordPartι ω).app (op a)).toFun ↔
      (∃ i, x i = 0) ∨ (tupleWord x : Cycle ι) = ω := by
  rw [mk_mem_range_traceWeightPartι_iff, toList_sum_ofFn_word]

/-- Every simplex of `B(ω)` other than the basepoint is a tuple of nonzero elements with cyclic word
`ω`. -/
theorem exists_eq_mk_of_ne_point {a : CyclicCategory} {z : (wordPart ω).obj (op a)}
    (hz : z ≠ ((wordPart ω).obj (op a)).point) :
    ∃ x : Fin (a.len + 1) → CoordinateAxesMonoid ι, (∀ i, x i ≠ 0) ∧
      (tupleWord x : Cycle ι) = ω ∧ ((wordPartι ω).app (op a)).toFun z = mk x := by
  obtain ⟨x, hx⟩ := mk_surjective (((wordPartι ω).app (op a)).toFun z)
  have h₀ : ¬ ∃ i, x i = 0 := fun h ↦ hz <| Pointed.wedgeSummandι_app_injective _ _ _ _ <|
    hx.symm.trans <| (mk_eq_point_iff.2 h).trans ((wordPartι ω).app (op a)).map_point.symm
  exact ⟨x, not_exists.1 h₀,
    (mk_mem_range_wordPartι_iff.1 ⟨z, hx.symm⟩).resolve_left h₀, hx.symm⟩

/-- **Low degrees.** If `ω` has length `m` and no cyclic repetitions, then `B(ω)` consists of the
basepoint in degrees `n < m - 1`. -/
theorem subsingleton_wordPart_obj (hω : ω.Chain (· ≠ ·)) {a : CyclicCategory}
    (ha : a.len + 1 < ω.length) : Subsingleton ((wordPart ω).obj (op a)) := by
  refine subsingleton_of_forall_eq (Pointed.point _) fun z ↦ by_contra fun hz ↦ ?_
  obtain ⟨x, hx, rfl, -⟩ := exists_eq_mk_of_ne_point hz
  rw [Cycle.length_coe, length_tupleWord_eq_card hx hω] at ha
  exact ha.not_ge ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))

/-- **The bottom simplices.** If `ω` has length `m` and no cyclic repetitions, then the simplices of
`B(ω)` in degree `m - 1` other than the basepoint are the tuples `(x_{v 0}, x_{v 1}, …)` for the
words `v` of length `m` which represent `ω`. -/
theorem ne_point_iff_exists_eq_mk_X (hω : ω.Chain (· ≠ ·)) {a : CyclicCategory}
    (ha : a.len + 1 = ω.length) {z : (wordPart ω).obj (op a)} :
    z ≠ ((wordPart ω).obj (op a)).point ↔ ∃ v : Fin (a.len + 1) → ι,
      (List.ofFn v : Cycle ι) = ω ∧ ((wordPartι ω).app (op a)).toFun z = mk fun i ↦ X (v i) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl, hzx⟩ := exists_eq_mk_of_ne_point hz
    rw [Cycle.length_coe, length_tupleWord_eq_card hx hω] at ha
    have h (i : Fin (a.len + 1)) : ∃ j, x i = X j :=
      (eq_one_or_exists_eq_X hx hω i).resolve_left <|
        Finset.filter_card_eq (ha.symm.trans (Finset.card_fin _).symm) i (Finset.mem_univ i)
    choose v hv using h
    obtain rfl : x = fun i ↦ X (v i) := funext hv
    exact ⟨v, by rw [tupleWord_X], hzx⟩
  · rintro ⟨v, -, hv⟩ rfl
    have h := mk_eq_point_iff.1 (hv.symm.trans ((wordPartι ω).app (op a)).map_point)
    simp at h

/-- **High degrees.** If `ω` has length `m`, then every simplex of `B(ω)` in a degree greater than
`m` is degenerate. -/
theorem exists_map_σ_eq {n : ℕ} (hn : ω.length ≤ n)
    (z : (wordPart ω).obj (op (.mk (n + 1)))) :
    ∃ (i : Fin (n + 1)) (y : (wordPart ω).obj (op (.mk n))),
      ((wordPart ω).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op).toFun y = z := by
  by_cases hz : z = ((wordPart ω).obj (op (.mk (n + 1)))).point
  · exact ⟨0, Pointed.point _, (Pointed.Hom.map_point _).trans hz.symm⟩
  obtain ⟨x, hx, rfl, hzx⟩ := exists_eq_mk_of_ne_point hz
  obtain ⟨i, hi⟩ := exists_succ_eq_one hx hn
  have hσ : ((reducedCyclicBar (CoordinateAxesMonoid ι)).map
      (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op).toFun
        (mk (a := .mk n) (i.succ.removeNth x)) = mk (a := .mk (n + 1)) x := by
    refine (map_σ_mk i _).trans (congrArg _ ?_)
    rw [← hi]
    exact Fin.insertNth_self_removeNth _ _
  obtain ⟨y, -, hy⟩ := Pointed.exists_wedgeSummand_map_eq _ _ _ hz (hσ.trans hzx.symm)
  exact ⟨i, y, hy⟩

section Nil

variable (ι)

/-- The simplex `(1, …, 1)` of `B(∅)`. -/
private def nilOne (a : CyclicCategory) : (wordPart (Cycle.nil : Cycle ι)).obj (op a) :=
  ⟨mk 1, (Pointed.mem_range_wedgeSummandι_app _ _).1 <| mk_mem_range_wordPartι_iff.2 <| .inr <|
    (Cycle.coe_eq_nil _).2 <|
      (tupleWord_eq_nil_iff fun _ ↦ one_ne_zero (α := CoordinateAxesMonoid ι)).2 fun _ ↦ rfl⟩

/-- In a fixed degree, the map from `S⁰` to `B(∅)`. -/
private def nilApp (a : CyclicCategory) :
    typeToPointed.obj PUnit.{u + 1} ⟶ (wordPart (Cycle.nil : Cycle ι)).obj (op a) where
  toFun y := Option.elim y (Pointed.point _) fun _ ↦ nilOne ι a
  map_point := rfl

private theorem nilApp_bijective (a : CyclicCategory) : Function.Bijective (nilApp ι a).toFun := by
  have h₀ : nilOne ι a ≠ Pointed.point _ := fun h ↦ by
    simpa using mk_eq_point_iff.1 (congrArg Subtype.val h)
  constructor
  · rintro (_ | _) (_ | _) h
    · rfl
    · exact absurd h.symm h₀
    · exact absurd h h₀
    · rfl
  · intro z
    by_cases hz : z = Pointed.point _
    · exact ⟨none, hz.symm⟩
    · obtain ⟨x, hx, hω, hzx⟩ := exists_eq_mk_of_ne_point hz
      obtain rfl : x = 1 := funext ((tupleWord_eq_nil_iff hx).1 ((Cycle.coe_eq_nil _).1 hω))
      exact ⟨some PUnit.unit, Pointed.wedgeSummandι_app_injective _ _ _ _ <|
        (Pointed.wedgeSummandι_app_toFun _ _ _ _ _).trans hzx.symm⟩

/-- **`S⁰ ≅ B(∅)`.** The part of the empty word is the constant cyclic pointed set on the pointed
set with two elements. -/
def constIsoWordPartNil :
    (Functor.const _).obj (typeToPointed.obj PUnit.{u + 1}) ≅ wordPart (Cycle.nil : Cycle ι) :=
  ConnesCyclicObject.isoMk
    (fun a ↦ Pointed.Iso.mk (Equiv.ofBijective _ (nilApp_bijective ι a.unop)) rfl)
    fun a b f ↦ Pointed.Hom.ext (funext fun y ↦ by
      -- `typeToPointed.obj PUnit` is `Option PUnit`, and `nilApp` is defined by cases on it.
      rcases y with _ | _
      · exact ((wordPart (Cycle.nil : Cycle ι)).map _).map_point.symm
      · exact Subtype.ext <| (congrArg mk (ParacyclicCategory.barMap_one f).symm).trans
          (map_toCyclic_map_mk f _).symm)

/-- The isomorphism `S⁰ ≅ B(∅)` sends the element other than the basepoint to `(1, …, 1)`. -/
@[simp]
theorem val_constIsoWordPartNil_hom_app_some (a : CyclicCategory) :
    (((constIsoWordPartNil ι).hom.app (op a)).toFun (some PUnit.unit)).val = mk 1 := by
  rw [constIsoWordPartNil, ConnesCyclicObject.isoMk_hom_app]
  -- `Pointed.Iso.mk` has the underlying map `nilApp`, with value `nilOne`, by definition.
  rfl

end Nil

end CoordinateAxesMonoid

end TauCeti
