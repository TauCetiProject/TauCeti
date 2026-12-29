/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Weight
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Pointed
public import TauCeti.CategoryTheory.Category.Pointed.Wedge

/-!
# The weight decomposition of the reduced cyclic bar construction

Let `w` be a weight on a monoid with zero `P` (`TauCeti.PointedMonoidWeight`), with values in an
additive monoid `W`: weights add in nonzero products. The faces, degeneracies and rotations of the
reduced cyclic bar construction `B^cy(P)` send a tuple `(x₀, …, xₙ)` of nonzero elements either to
the basepoint or to a tuple with the same total weight `w x₀ + ⋯ + w xₙ`, up to a cyclic rotation of
the summands.

If `W` is commutative the rotation does not matter, and `B^cy(P)` is the wedge of the cyclic pointed
sets `B^cy(P; m)` formed by the basepoint and the tuples of total weight `m`. For truncated
polynomial algebras and cusps this splits topological Hochschild homology into the pieces on which
it is computed.

In general, let `t` be a function on `W` with `t (a + b) = t (b + a)`. The structure maps preserve
the *trace weight* `t (w x₀ + ⋯ + w xₙ)` of the simplices which they do not send to the basepoint,
and `B^cy(P)` is the wedge of the parts on which it is constant.
If `W` is a free monoid and `t` sends a word to its cyclic word, this is the splitting by cyclic
words which is used for coordinate axes.

## Main definitions

* `TauCeti.reducedCyclicBar.traceWeight w t`: the trace weight `t (w x₀ + ⋯ + w xₙ)` of a simplex.
* `TauCeti.reducedCyclicBar.traceWeightPart w t ht l`: the cyclic pointed set of simplices of trace
  weight `l`, with its inclusion `TauCeti.reducedCyclicBar.traceWeightPartι w t ht l` into
  `B^cy(P)`.
* `TauCeti.reducedCyclicBar.constIsoTraceWeightPart`: the isomorphism of `S⁰` with a part whose only
  tuples are the tuples `(1, …, 1)`.
* `TauCeti.reducedCyclicBar.weightPart w m`: the cyclic pointed set `B^cy(P; m)`, for commutative
  `W`, with its inclusion `TauCeti.reducedCyclicBar.weightPartι w m` into `B^cy(P)`.

## Main results

* `TauCeti.reducedCyclicBar.traceWeight_map`: the structure maps preserve the trace weight of
  the simplices which they do not send to the basepoint.
* `TauCeti.reducedCyclicBar.exists_traceWeightPartι_app_eq_mk_of_ne_point`: the simplices of
  a part other than the basepoint are tuples of nonzero elements.
* `TauCeti.reducedCyclicBar.exists_traceWeightPart_map_σ_eq`: a tuple in a part with an entry `1`
  after the first entry is degenerate in that part.
* `TauCeti.reducedCyclicBar.isColimitTraceWeightPart`,
  `TauCeti.reducedCyclicBar.isColimitWeightPart`: `B^cy(P)` is the wedge of its parts.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u v w

namespace TauCeti

open ParacyclicCategory (toCyclic barMap)

section Trace

variable {P : Type u} {W : Type v} {T : Type w} [MonoidWithZero P] [AddMonoid W]

/-- The action of `Λ_∞` on tuples preserves the total weight up to a cyclic rotation of the
summands, provided that no entry of the result is zero. -/
lemma PointedMonoidWeight.apply_sum_ofFn_barMap (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) {a b : ParacyclicCategory} (f : a ⟶ b)
    (x : Fin (b.len + 1) → P) (h : ∀ j, barMap f x j ≠ 0) :
    t (List.ofFn fun j ↦ w (barMap f x j)).sum = t (List.ofFn fun i ↦ w (x i)).sum := by
  have key : (fun j ↦ Multiplicative.ofAdd (w (barMap f x j))) =
      barMap f fun i ↦ Multiplicative.ofAdd (w (x i)) := funext fun j ↦ by
    have hj := h j
    rw [ParacyclicCategory.barMap_apply] at hj
    simp only [ParacyclicCategory.barMap_apply, w.map_list_prod hj, ofAdd_list_prod, List.map_map,
      ← Function.comp_def, comp_periodicExtension]
  have := ParacyclicCategory.apply_prod_ofFn_barMap (t ∘ Multiplicative.toAdd)
    (fun a b ↦ by simpa only [Function.comp_apply, toAdd_mul] using ht a.toAdd b.toAdd) f
    fun i ↦ Multiplicative.ofAdd (w (x i))
  rw [← key] at this
  simpa [toAdd_list_sum, List.map_ofFn, Function.comp_def] using this

namespace reducedCyclicBar

/-- The trace weight of a simplex: the value `t (w x₀ + ⋯ + w xₙ)` at a tuple `(x₀, …, xₙ)` of
nonzero elements, and `t 0` at the basepoint. If `t (a + b) = t (b + a)`, then the structure maps
preserve it on the simplices which they do not send to the basepoint. -/
def traceWeight (w : PointedMonoidWeight P W) (t : W → T) (a : CyclicCategoryᵒᵖ) :
    (reducedCyclicBar P).obj a → T :=
  elim (a := a.unop) (t 0) fun x ↦ t (List.ofFn fun i ↦ w (x i)).sum

/-- The basepoint has trace weight `t 0`. -/
@[simp]
lemma traceWeight_point (w : PointedMonoidWeight P W) (t : W → T) (a : CyclicCategoryᵒᵖ) :
    traceWeight w t a ((reducedCyclicBar P).obj a).point = t 0 :=
  elim_point _ _

/-- The trace weight of a tuple `(x₀, …, xₙ)` of nonzero elements is `t (w x₀ + ⋯ + w xₙ)`. -/
lemma traceWeight_mk (w : PointedMonoidWeight P W) (t : W → T) {a : CyclicCategory}
    {x : Fin (a.len + 1) → P} (hx : ∀ i, x i ≠ 0) :
    traceWeight w t (op a) (mk x) = t (List.ofFn fun i ↦ w (x i)).sum :=
  elim_mk _ _ hx

/-- If `t (a + b) = t (b + a)`, then the structure maps of `B^cy(P)` preserve the trace weight
`t (w x₀ + ⋯ + w xₙ)` of the simplices which they do not send to the basepoint. -/
lemma traceWeight_map (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) ⦃a b : CyclicCategoryᵒᵖ⦄ (f : a ⟶ b)
    (y : (reducedCyclicBar P).obj a)
    (hy : ((reducedCyclicBar P).map f).toFun y ≠ ((reducedCyclicBar P).obj b).point) :
    traceWeight w t b (((reducedCyclicBar P).map f).toFun y) = traceWeight w t a y := by
  obtain ⟨f, rfl⟩ : ∃ g, f = Quiver.Hom.op g := ⟨f.unop, rfl⟩
  induction f using CategoryTheory.Quotient.induction with
  | h f =>
    obtain ⟨x, rfl⟩ := mk_surjective y
    have h := map_toCyclic_map_mk f x
    have hf : ∀ j, barMap f x j ≠ 0 := by
      simpa using fun hj ↦ hy (h.trans (mk_eq_point_iff.2 hj))
    have hx : ∀ i, x i ≠ 0 := fun i hi ↦
      (ParacyclicCategory.exists_barMap_eq_zero f ⟨i, hi⟩).elim hf
    -- `h` and `traceWeight_mk` cannot be used to rewrite, as `mk x` for `x` indexed by
    -- `Fin (b.len + 1)` is a simplex over `toCyclic.obj b` only up to unfolding.
    exact (congrArg _ h).trans ((traceWeight_mk w t hf).trans
      ((w.apply_sum_ofFn_barMap t ht f x hf).trans (traceWeight_mk w t hx).symm))

/-- The part of the reduced cyclic bar construction of trace weight `l`: the basepoint and the
tuples of nonzero elements with `t (w x₀ + ⋯ + w xₙ) = l`. It is an abbreviation, so that the lemmas
on `Pointed.wedgeSummand` and `Pointed.wedgeSummandι` apply, for example that the inclusion into
`B^cy(P)` is injective. -/
abbrev traceWeightPart (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) : ConnesCyclicObject Pointed.{u} :=
  Pointed.wedgeSummand (traceWeight w t) (traceWeight_map w t ht) l

/-- The inclusion of the part of trace weight `l` into the reduced cyclic bar construction. -/
abbrev traceWeightPartι (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) : traceWeightPart w t ht l ⟶ reducedCyclicBar P :=
  Pointed.wedgeSummandι (traceWeight w t) (traceWeight_map w t ht) l

/-- **The weight decomposition.** The reduced cyclic bar construction is the coproduct of its parts
of fixed trace weight in cyclic pointed sets, that is, their wedge. -/
def isColimitTraceWeightPart (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) :
    IsColimit (Cofan.mk (reducedCyclicBar P) (traceWeightPartι w t ht)) :=
  Pointed.isColimitWedgeSummand (traceWeight w t) (traceWeight_map w t ht)

/-- A tuple lies in the part of trace weight `l` exactly when it gives the basepoint or has trace
weight `l`. -/
lemma mk_mem_range_traceWeightPartι_iff (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) {a : CyclicCategory} {x : Fin (a.len + 1) → P} :
    mk x ∈ Set.range ((traceWeightPartι w t ht l).app (op a)).toFun ↔
      (∃ i, x i = 0) ∨ t (List.ofFn fun i ↦ w (x i)).sum = l := by
  refine (Pointed.mem_range_wedgeSummandι_app _ _).trans ?_
  rw [mk_eq_point_iff]
  by_cases hx : ∃ i, x i = 0
  · simp [hx]
  · rw [traceWeight_mk w t (not_exists.1 hx)]

/-- Every simplex of the part of trace weight `l` other than the basepoint is a tuple of nonzero
elements of trace weight `l`. -/
lemma exists_traceWeightPartι_app_eq_mk_of_ne_point {w : PointedMonoidWeight P W} {t : W → T}
    {ht : ∀ a b, t (a + b) = t (b + a)} {l : T} {a : CyclicCategory}
    {z : (traceWeightPart w t ht l).obj (op a)}
    (hz : z ≠ ((traceWeightPart w t ht l).obj (op a)).point) :
    ∃ x : Fin (a.len + 1) → P, (∀ i, x i ≠ 0) ∧ t (List.ofFn fun i ↦ w (x i)).sum = l ∧
      ((traceWeightPartι w t ht l).app (op a)).toFun z = mk x := by
  obtain ⟨x, hx⟩ := mk_surjective (((traceWeightPartι w t ht l).app (op a)).toFun z)
  have h₀ : ¬ ∃ i, x i = 0 := fun h ↦ hz <| Pointed.wedgeSummandι_app_injective _ _ _ _ <|
    hx.symm.trans <| (mk_eq_point_iff.2 h).trans
      ((traceWeightPartι w t ht l).app (op a)).map_point.symm
  exact ⟨x, not_exists.1 h₀,
    ((mk_mem_range_traceWeightPartι_iff w t ht l).1 ⟨z, hx.symm⟩).resolve_left h₀, hx.symm⟩

/-- If a simplex of the part of trace weight `l` is given by a tuple whose entry after the `i`-th
one is `1`, then it is the `i`-th degeneracy of a simplex of that part. -/
lemma exists_traceWeightPart_map_σ_eq {w : PointedMonoidWeight P W} {t : W → T}
    {ht : ∀ a b, t (a + b) = t (b + a)} {l : T} {n : ℕ}
    {z : (traceWeightPart w t ht l).obj (op (.mk (n + 1)))} {x : Fin (n + 2) → P}
    (hzx : ((traceWeightPartι w t ht l).app (op (.mk (n + 1)))).toFun z = mk (a := .mk (n + 1)) x)
    {i : Fin (n + 1)} (hi : x i.succ = 1) :
    ∃ y : (traceWeightPart w t ht l).obj (op (.mk n)), ((traceWeightPart w t ht l).map
      (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op).toFun y = z := by
  by_cases hz : z = ((traceWeightPart w t ht l).obj (op (.mk (n + 1)))).point
  · exact ⟨Pointed.point _, (Pointed.Hom.map_point _).trans hz.symm⟩
  have hσ : ((reducedCyclicBar P).map
      (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op).toFun
        (mk (a := .mk n) (i.succ.removeNth x)) = mk (a := .mk (n + 1)) x := by
    rw [map_σ_mk, ← hi, Fin.insertNth_self_removeNth]
  obtain ⟨y, -, hy⟩ := Pointed.exists_wedgeSummand_map_eq _ _ _ hz (hσ.trans hzx.symm)
  exact ⟨y, hy⟩

section Const

variable (w : PointedMonoidWeight P W) (t : W → T) (ht : ∀ a b, t (a + b) = t (b + a)) {l : T}

/-- The simplex `(1, …, 1)` of the part of trace weight `t 0`. -/
private def oneSimplex (hl : t 0 = l) (a : CyclicCategory) :
    (traceWeightPart w t ht l).obj (op a) :=
  ⟨mk 1, (Pointed.mem_range_wedgeSummandι_app _ _).1 <|
    (mk_mem_range_traceWeightPartι_iff w t ht l).2 <| .inr <| by simpa using hl⟩

private lemma oneSimplex_val (hl : t 0 = l) (a : CyclicCategory) :
    (oneSimplex w t ht hl a).val = mk 1 :=
  rfl

private lemma oneSimplex_ne_point [Nontrivial P] (hl : t 0 = l) (a : CyclicCategory) :
    oneSimplex w t ht hl a ≠ ((traceWeightPart w t ht l).obj (op a)).point := fun h ↦ by
  have h' := congrArg Subtype.val h
  rw [oneSimplex_val, Pointed.wedgeSummand_obj_point_val, mk_eq_point_iff] at h'
  simp at h'

private lemma map_oneSimplex (hl : t 0 = l) {a b : ParacyclicCategory} (f : a ⟶ b) :
    ((traceWeightPart w t ht l).map (toCyclic.map f).op).toFun
      (oneSimplex w t ht hl (toCyclic.obj b)) = oneSimplex w t ht hl (toCyclic.obj a) := by
  refine Subtype.ext ?_
  rw [Pointed.wedgeSummand_map_toFun_val, oneSimplex_val, oneSimplex_val]
  -- `map_toCyclic_map_mk` cannot be used to rewrite, as the lengths of `b` and `toCyclic.obj b`
  -- agree only up to unfolding.
  exact (map_toCyclic_map_mk f _).trans (congrArg mk (ParacyclicCategory.barMap_one f))

/-- In a fixed degree, the map from `S⁰` which hits the simplex `(1, …, 1)`. -/
private def constApp (hl : t 0 = l) (a : CyclicCategory) :
    typeToPointed.obj PUnit.{u + 1} ⟶ (traceWeightPart w t ht l).obj (op a) where
  toFun y := Option.elim y (Pointed.point _) fun _ ↦ oneSimplex w t ht hl a
  map_point := rfl

private lemma constApp_none (hl : t 0 = l) (a : CyclicCategory) :
    (constApp w t ht hl a).toFun none = ((traceWeightPart w t ht l).obj (op a)).point :=
  rfl

private lemma constApp_some (hl : t 0 = l) (a : CyclicCategory) (y : PUnit.{u + 1}) :
    (constApp w t ht hl a).toFun (some y) = oneSimplex w t ht hl a :=
  rfl

/-- If `(1, …, 1)` is the only tuple in the part of trace weight `l`, then it is the only simplex
other than the basepoint. -/
private lemma eq_oneSimplex (hl : t 0 = l)
    (h : ∀ {n : ℕ} {x : Fin (n + 1) → P}, (∀ i, x i ≠ 0) →
      t (List.ofFn fun i ↦ w (x i)).sum = l → x = 1)
    {a : CyclicCategory} {z : (traceWeightPart w t ht l).obj (op a)}
    (hz : z ≠ ((traceWeightPart w t ht l).obj (op a)).point) : z = oneSimplex w t ht hl a := by
  obtain ⟨x, hx, hxl, hzx⟩ := exists_traceWeightPartι_app_eq_mk_of_ne_point hz
  rw [h hx hxl, Pointed.wedgeSummandι_app_toFun] at hzx
  exact Subtype.ext (hzx.trans (oneSimplex_val w t ht hl a).symm)

private lemma constApp_bijective [Nontrivial P] (hl : t 0 = l)
    (h : ∀ {n : ℕ} {x : Fin (n + 1) → P}, (∀ i, x i ≠ 0) →
      t (List.ofFn fun i ↦ w (x i)).sum = l → x = 1) (a : CyclicCategory) :
    Function.Bijective (constApp w t ht hl a).toFun := by
  have h₀ := oneSimplex_ne_point w t ht hl a
  constructor
  · rintro (_ | _) (_ | _) h
    · rfl
    · rw [constApp_none, constApp_some] at h
      exact absurd h.symm h₀
    · rw [constApp_none, constApp_some] at h
      exact absurd h h₀
    · rfl
  · intro z
    by_cases hz : z = Pointed.point _
    · exact ⟨none, (constApp_none w t ht hl a).trans hz.symm⟩
    · exact ⟨some PUnit.unit,
        (constApp_some w t ht hl a _).trans (eq_oneSimplex w t ht hl h hz).symm⟩

/-- **A part isomorphic to `S⁰`.** If `(1, …, 1)` is the only tuple of nonzero elements of trace
weight `l` in every degree, then the part of trace weight `l` is the constant cyclic pointed set on
the pointed set with two elements. -/
def constIsoTraceWeightPart [Nontrivial P] (hl : t 0 = l)
    (h : ∀ {n : ℕ} {x : Fin (n + 1) → P}, (∀ i, x i ≠ 0) →
      t (List.ofFn fun i ↦ w (x i)).sum = l → x = 1) :
    (Functor.const _).obj (typeToPointed.obj PUnit.{u + 1}) ≅ traceWeightPart w t ht l :=
  ConnesCyclicObject.isoMk
    (fun a ↦ Pointed.Iso.mk (Equiv.ofBijective _ (constApp_bijective w t ht hl h a.unop)) rfl)
    fun a b f ↦ Pointed.Hom.ext (funext fun y ↦ by
      rw [Pointed.Hom.comp_toFun', Pointed.Hom.comp_toFun', Function.comp_apply,
        Function.comp_apply]
      -- The constant functor sends `f` to the identity, and `Pointed.Iso.mk` has the underlying map
      -- `constApp`, by definition.
      rcases y with _ | y
      · exact (constApp_none w t ht hl _).trans <| (Pointed.Hom.map_point _).symm.trans <|
          congrArg _ (constApp_none w t ht hl _).symm
      · exact (constApp_some w t ht hl _ y).trans <| (map_oneSimplex w t ht hl f).symm.trans <|
          congrArg _ (constApp_some w t ht hl _ y).symm)

/-- The isomorphism `constIsoTraceWeightPart` sends the element other than the basepoint to
`(1, …, 1)`. -/
@[simp]
lemma val_constIsoTraceWeightPart_hom_app_some [Nontrivial P] (hl : t 0 = l)
    (h : ∀ {n : ℕ} {x : Fin (n + 1) → P}, (∀ i, x i ≠ 0) →
      t (List.ofFn fun i ↦ w (x i)).sum = l → x = 1) (a : CyclicCategory) :
    (((constIsoTraceWeightPart w t ht hl h).hom.app (op a)).toFun (some PUnit.unit)).val =
      mk 1 := by
  rw [constIsoTraceWeightPart, ConnesCyclicObject.isoMk_hom_app]
  -- `Pointed.Iso.mk` has the underlying map `constApp` by definition.
  exact (congrArg Subtype.val (constApp_some w t ht hl a _)).trans (oneSimplex_val w t ht hl a)

/-- The inverse of `constIsoTraceWeightPart` sends every simplex other than the basepoint to the
element of `S⁰` other than the basepoint. -/
lemma constIsoTraceWeightPart_inv_app_of_ne_point [Nontrivial P] (hl : t 0 = l)
    (h : ∀ {n : ℕ} {x : Fin (n + 1) → P}, (∀ i, x i ≠ 0) →
      t (List.ofFn fun i ↦ w (x i)).sum = l → x = 1) {a : CyclicCategory}
    {z : (traceWeightPart w t ht l).obj (op a)}
    (hz : z ≠ ((traceWeightPart w t ht l).obj (op a)).point) :
    ((constIsoTraceWeightPart w t ht hl h).inv.app (op a)).toFun z = some PUnit.unit := by
  have hz' : z = ((constIsoTraceWeightPart w t ht hl h).hom.app (op a)).toFun (some PUnit.unit) :=
    (eq_oneSimplex w t ht hl h hz).trans <| Subtype.ext <| (oneSimplex_val w t ht hl a).trans
      (val_constIsoTraceWeightPart_hom_app_some w t ht hl h a).symm
  have key := congrFun (congrArg Pointed.Hom.toFun
    ((constIsoTraceWeightPart w t ht hl h).hom_inv_id_app (op a))) (some PUnit.unit)
  rw [Pointed.Hom.comp_toFun', Pointed.Hom.id_toFun'] at key
  -- It remains to evaluate the composite and `id` at `some PUnit.unit`, which is by definition.
  exact (congrArg _ hz').trans key

end Const

end reducedCyclicBar

end Trace

variable {P : Type u} {W : Type v} [MonoidWithZero P] [AddCommMonoid W]

namespace reducedCyclicBar

/-- The weight `m` part `B^cy(P; m)` of the reduced cyclic bar construction: the basepoint and the
tuples of nonzero elements of total weight `m`. It is an abbreviation, so that the lemmas on
`Pointed.wedgeSummand` and `Pointed.wedgeSummandι` apply, for example that the inclusion into
`B^cy(P)` is injective. -/
abbrev weightPart (w : PointedMonoidWeight P W) (m : W) : ConnesCyclicObject Pointed.{u} :=
  traceWeightPart w id add_comm m

/-- The inclusion of the weight `m` part into the reduced cyclic bar construction. -/
abbrev weightPartι (w : PointedMonoidWeight P W) (m : W) : weightPart w m ⟶ reducedCyclicBar P :=
  traceWeightPartι w id add_comm m

/-- **The weight decomposition.** The reduced cyclic bar construction is the coproduct of its weight
parts in cyclic pointed sets, that is, their wedge. -/
def isColimitWeightPart (w : PointedMonoidWeight P W) :
    IsColimit (Cofan.mk (reducedCyclicBar P) (weightPartι w)) :=
  isColimitTraceWeightPart w id add_comm

/-- A tuple lies in the weight `m` part exactly when it gives the basepoint or has total weight `m`.
-/
lemma mk_mem_range_weightPartι_iff (w : PointedMonoidWeight P W) (m : W) {a : CyclicCategory}
    {x : Fin (a.len + 1) → P} :
    mk x ∈ Set.range ((weightPartι w m).app (op a)).toFun ↔
      (∃ i, x i = 0) ∨ ∑ i, w (x i) = m := by
  rw [mk_mem_range_traceWeightPartι_iff, id_eq, List.sum_ofFn]

end reducedCyclicBar

end TauCeti
