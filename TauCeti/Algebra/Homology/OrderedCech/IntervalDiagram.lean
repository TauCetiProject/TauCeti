/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TauCeti.Algebra.Homology.OrderedCech.Cone
public import TauCeti.Algebra.Homology.TotalComplex.Additive
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.Order.Extension.Linear
import TauCeti.Data.Finset.Basic

/-!
# Interval diagrams and their flag totals

Let `S` be a partially ordered set. An *interval diagram* `A` on `S` (`TauCeti.IntervalDiagram`)
assigns an object `A[s, t]` to every interval `s ≤ t` of `S`, and an arrow `A[s, t] ⟶ A[s', t']`
to every inclusion `s ≤ s' ≤ t' ≤ t` of intervals, functorially. A *flag* of `S` is a chain
`s₀ < ⋯ < sₚ`; it spans the interval `[s₀, sₚ]`. For an interval diagram of chain complexes the
*total* (Pardon, Definition A.7.2) is the complex

`Tot A = ⨁ₚ ⨁_{s₀ < ⋯ < sₚ} A[s₀, sₚ][p]`

whose differential is the alternating sum `∑ₖ (-1)ᵏ` of the arrows of `A` to the flags with `sₖ`
deleted plus `(-1)ᵖ` times the internal differential, following the sign convention of Mathlib's
total complexes. Implicit atlases glue local virtual chain complexes with
this finite homotopy colimit over the subsets of an index set.

The construction here proceeds in two steps.

* The *flag complex* `IntervalDiagram.flagComplex A` is the chain complex whose degree `p` term is
  the coproduct of the `A[s₀, sₚ]` over the flags with `p + 1` vertices, with the alternating
  deletion differential (`IntervalDiagram.flagComplexι_d`). It is the ordered Čech complex
  (`CategoryTheory.Functor.orderedCechComplex`) of the functor on finite sets of vertices which
  sends a flag to `A[s₀, sₚ]` and every other set to the empty coproduct
  (`IntervalDiagram.flagFunctor`). Ordered Čech complexes need a linear order on the vertices, and
  flags are recorded as finite sets of the linear extension `LinearExtension S`, which lists the
  vertices of every flag in the order of `S` (`IntervalDiagram.IsFlag.le_iff`). The sign `(-1)ᵏ`
  is the orientation of a simplex by the order of its vertices.
* For an interval diagram of chain complexes the flag complex is a first-quadrant bicomplex, and
  the total `IntervalDiagram.total A` is its total complex: flags with `p + 1` vertices sit in
  column `p`, raising the degree by `p`. The complexes are `ℕ`-graded chain complexes. A cochain
  complex bounded above, such as the relative chains `C_(d - q)` indexed by `q`, is one after
  reindexing, and then flag length `p` lowers the cochain degree by `p`, as in Pardon.

The two results are Pardon's Lemmas A.7.4 and A.7.3.

* **Quasi-isomorphisms of diagrams** (`IntervalDiagram.quasiIso_totalMap`). On a finite poset, a map
  of interval diagrams which is a quasi-isomorphism on every interval induces a
  quasi-isomorphism of totals. The map is a quasi-isomorphism on every column of the flag
  bicomplexes, since homology preserves finite coproducts
  (`HomologicalComplex.quasiIso_of_isColimit_cofan`), and the comparison of total complexes with
  quasi-isomorphic rows (`HomologicalComplex₂.quasiIso_total_map_of_rows`) applies to the flipped
  bicomplexes.
* **A greatest value computes the total** (`IntervalDiagram.quasiIso_vertexι`). Let `T ⊆ S` be
  order-connected with a greatest element `m`, and let `A` be acyclic on the intervals not
  contained in `T`. If every arrow `A[s, t] ⟶ A[s, t']` shrinking an interval in `T` at its upper
  end is a quasi-isomorphism, then the inclusion `IntervalDiagram.vertexι A m` of `A[m, m]` in the
  total, as the summand of the one-vertex flag `m`, is a quasi-isomorphism. For `T = S` with a
  greatest element `⊤` this is Pardon's Lemma A.7.3 (`IntervalDiagram.quasiIso_vertexι_top`); the
  relative form computes the total of a diagram that is acyclic away from `T`, such as the stalk
  at a point of a diagram of sheaves supported on the members of an open cover. The cone diagram,
  `[s, t] ↦ A[s, m]` on the intervals in `T` and zero elsewhere, maps to `A` by the arrows
  `A[s, m] ⟶ A[s, t]` on the intervals in `T` and by the zero map into an acyclic complex
  elsewhere. Both are quasi-isomorphisms, so its total is quasi-isomorphic to that of `A` by the
  first result. In the cone diagram, adjoining `m` to a flag does not change its value, so its
  flag complex is the ordered Čech complex of a cone with vertex `m`, and `σ ↦ ± (σ ∪ {m})`
  contracts every row of its flag bicomplex onto `A[m, m]`
  (`CategoryTheory.Functor.orderedCechHomotopyEquivOfVertex`).

## Main definitions

* `TauCeti.IntervalDiagram S C`: interval diagrams on `S` with values in `C`.
* `TauCeti.IntervalDiagram.IsFlag`, `TauCeti.IntervalDiagram.flagInterval`: flags and the
  intervals they span.
* `TauCeti.IntervalDiagram.flagComplex`, `TauCeti.IntervalDiagram.flagComplexι`: the flag complex
  and its summand inclusions, which exhibit each of its terms as a coproduct
  (`TauCeti.IntervalDiagram.isColimitFlagComplexCofan`); the flag complex as a functor
  (`TauCeti.IntervalDiagram.flagComplexFunctor`).
* `TauCeti.IntervalDiagram.total`, `TauCeti.IntervalDiagram.totalMap`: the total and the maps
  induced on it by maps of interval diagrams, together the functor
  `TauCeti.IntervalDiagram.totalFunctor`, isomorphic to the total complex of the flipped flag
  complex (`TauCeti.IntervalDiagram.totalFunctorIsoFlip`).
* `TauCeti.IntervalDiagram.vertexFlagι`, `TauCeti.IntervalDiagram.vertexι`: the inclusions of
  the value `A[m, m]` in the column `0` of the flag complex and in the total. Both are natural in
  the interval diagram (`TauCeti.IntervalDiagram.vertexFlagι_flagComplexMap_f`,
  `TauCeti.IntervalDiagram.vertexNatTrans`), and the legs of a cocone restrict on them to the leg
  at `[m, m]` (`TauCeti.IntervalDiagram.vertexFlagι_flagComplexDescCocone`,
  `TauCeti.IntervalDiagram.vertexι_totalDesc`).
* `TauCeti.IntervalDiagram.totalDesc`: the chain map from the total to the point of a cocone over
  `A`, given by the legs on the one-vertex flags and by zero on the longer flags. Pardon's global
  trace of an implicit atlas is of this form.

## Main results

* `TauCeti.IntervalDiagram.flagComplexι_d`: the alternating deletion differential.
* `TauCeti.IntervalDiagram.quasiIso_totalMap`: Pardon, Lemma A.7.4.
* `TauCeti.IntervalDiagram.quasiIso_vertexι`, `TauCeti.IntervalDiagram.quasiIso_vertexι_top`:
  Pardon, Lemma A.7.3.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.7 (interval
  diagrams, Definitions A.7.1–A.7.2, and Lemmas A.7.3–A.7.4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S]

/-- A *flag* of `S` is a nonempty finite chain `s₀ < ⋯ < sₚ`. Flags are recorded as finite sets of
the linear extension `LinearExtension S`, whose order agrees with that of `S` on a chain
(`IntervalDiagram.IsFlag.le_iff`), so that the vertices of a flag are listed in the same order by
both. -/
structure IsFlag (s : Finset (LinearExtension S)) : Prop where
  nonempty : s.Nonempty
  total : ∀ a ∈ s, ∀ b ∈ s, ofLinearExtension a ≤ ofLinearExtension b ∨
    ofLinearExtension b ≤ ofLinearExtension a

namespace IsFlag

variable {s t : Finset (LinearExtension S)}

/-- On a flag the order of the linear extension is the order of `S`. -/
lemma le_iff (hs : IsFlag s) {a b : LinearExtension S} (ha : a ∈ s) (hb : b ∈ s) :
    a ≤ b ↔ ofLinearExtension a ≤ ofLinearExtension b := by
  refine ⟨fun hab ↦ ?_, le_of_ofLinearExtension_le⟩
  rcases hs.total a ha b hb with h | h
  · exact h
  · obtain rfl : b = a := le_antisymm (le_of_ofLinearExtension_le h) hab
    exact le_rfl

/-- A nonempty subset of a flag is a flag. -/
lemma mono (hs : IsFlag s) (hts : t ⊆ s) (ht : t.Nonempty) : IsFlag t :=
  ⟨ht, fun a ha b hb ↦ hs.total a (hts ha) b (hts hb)⟩

/-- A singleton is a flag. -/
lemma singleton (a : LinearExtension S) : IsFlag {a} :=
  ⟨singleton_nonempty a, by simp⟩

/-- The least vertex of a flag is below each of its vertices in the order of `S`. -/
lemma min'_le (hs : IsFlag s) {a : LinearExtension S} (ha : a ∈ s) :
    ofLinearExtension (s.min' hs.nonempty) ≤ ofLinearExtension a :=
  (hs.le_iff (s.min'_mem hs.nonempty) ha).1 (s.min'_le a ha)

/-- The greatest vertex of a flag is above each of its vertices in the order of `S`. -/
lemma le_max' (hs : IsFlag s) {a : LinearExtension S} (ha : a ∈ s) :
    ofLinearExtension a ≤ ofLinearExtension (s.max' hs.nonempty) :=
  (hs.le_iff ha (s.max'_mem hs.nonempty)).1 (s.le_max' a ha)

end IsFlag

/-- The interval `[s₀, sₚ]` spanned by a flag `s₀ < ⋯ < sₚ`. -/
def flagInterval {s : Finset (LinearExtension S)} (hs : IsFlag s) : NonemptyInterval S :=
  ⟨(ofLinearExtension (s.min' hs.nonempty), ofLinearExtension (s.max' hs.nonempty)),
    hs.min'_le (s.max'_mem hs.nonempty)⟩

@[simp]
lemma flagInterval_fst {s : Finset (LinearExtension S)} (hs : IsFlag s) :
    (flagInterval hs).fst = ofLinearExtension (s.min' hs.nonempty) := (rfl)

@[simp]
lemma flagInterval_snd {s : Finset (LinearExtension S)} (hs : IsFlag s) :
    (flagInterval hs).snd = ofLinearExtension (s.max' hs.nonempty) := (rfl)

/-- The interval of a subflag lies in the interval of the flag. -/
lemma flagInterval_mono {s t : Finset (LinearExtension S)} (hs : IsFlag s) (ht : IsFlag t)
    (hts : t ⊆ s) : flagInterval ht ≤ flagInterval hs :=
  NonemptyInterval.le_def.2 ⟨hs.min'_le (hts (t.min'_mem ht.nonempty)),
    hs.le_max' (hts (t.max'_mem ht.nonempty))⟩

/-- The interval of the singleton flag `{a}` is the one-point interval `[a, a]`. -/
@[simp]
lemma flagInterval_singleton (a : LinearExtension S) :
    flagInterval (IsFlag.singleton a) = NonemptyInterval.pure (ofLinearExtension a) := by
  ext <;> simp [flagInterval]

end IntervalDiagram

/-- An *interval diagram* on a partially ordered set `S` with values in a category `C` assigns an
object `A[s, t]` to each interval `s ≤ t` of `S`, and a morphism `A[s, t] ⟶ A[s', t']` to each
inclusion `s ≤ s' ≤ t' ≤ t` of intervals, functorially (Pardon, Definition A.7.1). Intervals are
ordered by inclusion (`NonemptyInterval.le_def`), so an interval diagram is a contravariant functor
on them. -/
abbrev IntervalDiagram (S : Type w) [PartialOrder S] (C : Type u) [Category.{v} C] :=
  (NonemptyInterval S)ᵒᵖ ⥤ C

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S] {C : Type u} [Category.{v} C]

section PropCoprod

/-! ### Coproducts over the proofs of a proposition

The values of an interval diagram on the flags and of the cone diagram below are coproducts indexed
by the proofs of a proposition: the object itself if the proposition holds, and the empty coproduct
otherwise. -/

variable [HasCoproducts.{w} C] {P : Prop}

/-- The coproduct of the objects `X h` over the proofs `h` of a proposition `P`. -/
private abbrev propCoprod (X : P → C) : C :=
  ∐ fun h : ULift.{w} (PLift P) ↦ X h.down.down

/-- The inclusion of `X h` in the coproduct over the proofs of `P`. -/
private def propCoprodι (X : P → C) (h : P) : X h ⟶ propCoprod X :=
  Sigma.ι (fun h : ULift.{w} (PLift P) ↦ X h.down.down) ⟨⟨h⟩⟩

private lemma propCoprod_hom_ext {X : P → C} {Y : C} {f g : propCoprod X ⟶ Y}
    (h : ∀ h : P, propCoprodι X h ≫ f = propCoprodι X h ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun h' ↦ h h'.down.down

/-- The morphism out of the coproduct over the proofs of `P` given on each `X h`. -/
private def propCoprodDesc {X : P → C} {Y : C} (f : ∀ h : P, X h ⟶ Y) : propCoprod X ⟶ Y :=
  Sigma.desc fun h ↦ f h.down.down

@[reassoc (attr := simp)]
private lemma propCoprodι_propCoprodDesc {X : P → C} {Y : C} (f : ∀ h : P, X h ⟶ Y) (h : P) :
    propCoprodι X h ≫ propCoprodDesc f = f h :=
  Sigma.ι_comp_desc (fun h : ULift.{w} (PLift P) ↦ f h.down.down) ⟨⟨h⟩⟩

/-- If `P` holds, the inclusion of `X h` in the coproduct over the proofs of `P` is an
isomorphism. -/
private lemma isIso_propCoprodι (X : P → C) (h : P) : IsIso (propCoprodι X h) :=
  ⟨propCoprodDesc (Y := X h) fun _ ↦ 𝟙 _, by simp, propCoprod_hom_ext fun h' ↦ by
    rw [propCoprodι_propCoprodDesc_assoc, Category.id_comp, Category.comp_id]⟩

/-- If `P` fails, the coproduct over the proofs of `P` is a zero object. -/
private lemma isZero_propCoprod [HasZeroMorphisms C] {X : P → C} (h : ¬ P) :
    IsZero (propCoprod X) :=
  (IsZero.iff_id_eq_zero _).2 (propCoprod_hom_ext fun h' ↦ (h h').elim)

end PropCoprod

section Flags

variable [HasCoproducts.{w} C]

/-- The value of an interval diagram on a finite set `s` of vertices: `A[s₀, sₚ]` if `s` is a flag
`s₀ < ⋯ < sₚ`, and the empty coproduct otherwise. It is a coproduct indexed by the proofs that
`s` is a flag. -/
def flagObj (A : IntervalDiagram S C) (s : Finset (LinearExtension S)) : C :=
  propCoprod fun hs : IsFlag s ↦ A.obj (op (flagInterval hs))

/-- The inclusion of `A[s₀, sₚ]` in `IntervalDiagram.flagObj A s` for a flag `s`. -/
def flagObjι (A : IntervalDiagram S C) {s : Finset (LinearExtension S)} (hs : IsFlag s) :
    A.obj (op (flagInterval hs)) ⟶ A.flagObj s :=
  propCoprodι (fun hs : IsFlag s ↦ A.obj (op (flagInterval hs))) hs

/-- Morphisms out of `IntervalDiagram.flagObj A s` are determined on the summand of a flag. -/
@[ext]
lemma flagObj_hom_ext (A : IntervalDiagram S C) {s : Finset (LinearExtension S)} {Y : C}
    {f g : A.flagObj s ⟶ Y} (h : ∀ hs : IsFlag s, A.flagObjι hs ≫ f = A.flagObjι hs ≫ g) :
    f = g :=
  propCoprod_hom_ext (X := fun hs : IsFlag s ↦ A.obj (op (flagInterval hs))) h

/-- The morphism out of `IntervalDiagram.flagObj A s` given on the summand of a flag. -/
def flagObjDesc (A : IntervalDiagram S C) {s : Finset (LinearExtension S)} {Y : C}
    (f : ∀ hs : IsFlag s, A.obj (op (flagInterval hs)) ⟶ Y) : A.flagObj s ⟶ Y :=
  propCoprodDesc f

@[reassoc (attr := simp)]
lemma flagObjι_flagObjDesc (A : IntervalDiagram S C) {s : Finset (LinearExtension S)} {Y : C}
    (f : ∀ hs : IsFlag s, A.obj (op (flagInterval hs)) ⟶ Y) (hs : IsFlag s) :
    A.flagObjι hs ≫ A.flagObjDesc f = f hs :=
  propCoprodι_propCoprodDesc f hs

/-- On a flag `s` the summand inclusion `A[s₀, sₚ] ⟶ IntervalDiagram.flagObj A s` is an
isomorphism, as the coproduct is indexed by the proofs that `s` is a flag. -/
instance isIso_flagObjι (A : IntervalDiagram S C) {s : Finset (LinearExtension S)}
    (hs : IsFlag s) : IsIso (A.flagObjι hs) :=
  isIso_propCoprodι (fun hs : IsFlag s ↦ A.obj (op (flagInterval hs))) hs

variable [HasZeroMorphisms C]

@[simp]
lemma flagObjDesc_zero (A : IntervalDiagram S C) {s : Finset (LinearExtension S)} {Y : C} :
    (A.flagObjDesc fun _ ↦ 0 : A.flagObj s ⟶ Y) = 0 := by
  ext
  simp

/-- The restriction `A[s₀, sₚ] ⟶ A[t₀, t_q]` from a flag `s` to a subset `t ⊆ s`, which is zero when
`t` is empty. -/
def flagRestrict (A : IntervalDiagram S C) {s t : Finset (LinearExtension S)} (hs : IsFlag s)
    (hts : t ⊆ s) : A.obj (op (flagInterval hs)) ⟶ A.flagObj t :=
  if ht : t.Nonempty then
    A.map (homOfLE (flagInterval_mono hs (hs.mono hts ht) hts)).op ≫
      A.flagObjι (hs.mono hts ht)
  else 0

lemma flagRestrict_of_isFlag (A : IntervalDiagram S C) {s t : Finset (LinearExtension S)}
    (hs : IsFlag s) (hts : t ⊆ s) (ht : IsFlag t) :
    A.flagRestrict hs hts =
      A.map (homOfLE (flagInterval_mono hs ht hts)).op ≫ A.flagObjι ht := by
  simp [flagRestrict, ht.nonempty]

/-- The functor `s ↦ IntervalDiagram.flagObj A s` on finite sets of vertices, whose ordered Čech
complex is the flag complex of `A`. An inclusion `t ⊆ s` of flags goes to the arrow of `A` for the
inclusion of their intervals. -/
abbrev flagFunctor (A : IntervalDiagram S C) : (Finset (LinearExtension S))ᵒᵖ ⥤ C where
  obj s := A.flagObj s.unop
  map f := A.flagObjDesc fun hs ↦ A.flagRestrict hs (leOfHom f.unop)
  map_id s := by
    ext hs
    simp [flagRestrict_of_isFlag A hs _ hs]
  map_comp {X Y Z} f g := by
    ext hs
    rw [flagObjι_flagObjDesc, flagObjι_flagObjDesc_assoc]
    by_cases hu : Z.unop.Nonempty
    · have hZY : Z.unop ⊆ Y.unop := leOfHom g.unop
      have hYX : Y.unop ⊆ X.unop := leOfHom f.unop
      have hmid := hs.mono hYX (hu.mono hZY)
      rw [flagRestrict_of_isFlag A hs _ (hs.mono (hZY.trans hYX) hu),
        flagRestrict_of_isFlag A hs _ hmid, Category.assoc, flagObjι_flagObjDesc,
        flagRestrict_of_isFlag A hmid _ (hmid.mono hZY hu), ← Category.assoc, ← A.map_comp,
        ← op_comp, homOfLE_comp]
    · simp [flagRestrict, hu]

end Flags

/-- A flag with at least two vertices stays a flag when one vertex is deleted. -/
lemma IsFlag.erase {s : Finset (LinearExtension S)} (hs : IsFlag s) (hs₂ : 1 < #s)
    (i : LinearExtension S) : IsFlag (s.erase i) :=
  hs.mono (erase_subset i s) (by
    rw [← card_pos]
    have := card_sub_one_le_card_erase (s := s) (a := i)
    omega)

section Complex

variable [Preadditive C] [HasCoproducts.{w} C]

/-- The *flag complex* of an interval diagram `A`: in degree `p` it is the coproduct of the
`A[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ` of `S`, and its differential sends the summand of a flag
to the alternating sum `∑ₖ (-1)ᵏ` of the arrows of `A` to the flags with `sₖ` deleted
(`IntervalDiagram.flagComplexι_d`). It is the ordered Čech complex of
`IntervalDiagram.flagFunctor A`. -/
abbrev flagComplex (A : IntervalDiagram S C) : ChainComplex C ℕ :=
  A.flagFunctor.orderedCechComplex

/-- The inclusion of the summand `A[s₀, sₚ]` of a flag `s` with `p + 1` vertices in the degree `p`
term of the flag complex. -/
def flagComplexι (A : IntervalDiagram S C) {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) : A.obj (op (flagInterval hs)) ⟶ A.flagComplex.X p :=
  A.flagObjι hs ≫ A.flagFunctor.orderedCechComplexι ⟨s, hp⟩

/-- Morphisms out of a term of the flag complex agree when they agree on the summand of every
flag. -/
@[ext]
lemma flagComplex_hom_ext (A : IntervalDiagram S C) {p : ℕ} {Y : C}
    {f g : A.flagComplex.X p ⟶ Y}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (hp : #s = p + 1),
      A.flagComplexι hs hp ≫ f = A.flagComplexι hs hp ≫ g) : f = g := by
  refine Functor.orderedCechComplex_hom_ext _ fun ⟨s, hp⟩ ↦ A.flagObj_hom_ext fun hs ↦ ?_
  simpa only [flagComplexι, Category.assoc] using h s hs hp

/-- The flag complex differential on the summand of a flag `s = {s₀ < ⋯ < sₚ₊₁}` is the
alternating sum of the arrows of `A` to the flags `s ∖ {sₖ}`, with sign `(-1)ᵏ`, where `k` is the
number of vertices of `s` below the deleted one. -/
@[reassoc]
lemma flagComplexι_d (A : IntervalDiagram S C) {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1 + 1) :
    A.flagComplexι hs hp ≫ A.flagComplex.d (p + 1) p =
      ∑ i : s, ((-1 : ℤ) ^ #{j ∈ s | j < i.val}) •
        A.map (homOfLE (flagInterval_mono hs (hs.erase (by omega) i.val) (erase_subset _ _))).op ≫
          A.flagComplexι (hs.erase (by omega) i.val)
            (by rw [card_erase_of_mem i.property, hp, Nat.add_sub_cancel]) := by
  simp only [flagComplexι, Category.assoc]
  rw [Functor.ι_orderedCechComplex_d, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.comp_zsmul, flagObjι_flagObjDesc_assoc,
    flagRestrict_of_isFlag A hs _ (hs.erase (by omega) i.val), Category.assoc]

/-- The interval of the one-vertex flag `m` is the one-point interval `[m, m]`. -/
lemma flagInterval_singleton_toLinearExtension (m : S) :
    flagInterval (IsFlag.singleton (toLinearExtension m)) = NonemptyInterval.pure m := by
  simp

/-- The inclusion of `A[m, m]` as the summand of the one-vertex flag `m` in the column `0` of the
flag complex. -/
def vertexFlagι (A : IntervalDiagram S C) (m : S) :
    A.obj (op (NonemptyInterval.pure m)) ⟶ A.flagComplex.X 0 :=
  A.map (homOfLE (flagInterval_singleton_toLinearExtension m).le).op ≫
    A.flagComplexι (IsFlag.singleton (toLinearExtension m)) (card_singleton _)

/-- The summand inclusion of a one-vertex flag is the summand inclusion of the flag complex,
after the identification of the interval of the flag `m` with `[m, m]`. -/
lemma vertexFlagι_def (A : IntervalDiagram S C) (m : S) :
    A.vertexFlagι m = A.map (homOfLE (flagInterval_singleton_toLinearExtension m).le).op ≫
      A.flagComplexι (IsFlag.singleton (toLinearExtension m)) (card_singleton _) :=
  (rfl)

end Complex

section Desc

variable [Preadditive C] [HasCoproducts.{w} C]

/-- The morphism out of the degree `p` term of the flag complex given on the summand of every
flag with `p + 1` vertices. -/
def flagComplexDesc (A : IntervalDiagram S C) {p : ℕ} {Y : C}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s), #s = p + 1 →
      (A.obj (op (flagInterval hs)) ⟶ Y)) : A.flagComplex.X p ⟶ Y :=
  A.flagFunctor.orderedCechComplexDesc fun s ↦ A.flagObjDesc fun hs ↦ f s.val hs s.property

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexDesc (A : IntervalDiagram S C) {p : ℕ} {Y : C}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s), #s = p + 1 →
      (A.obj (op (flagInterval hs)) ⟶ Y))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    A.flagComplexι hs hp ≫ A.flagComplexDesc f = f s hs hp := by
  simp only [flagComplexι, flagComplexDesc, Category.assoc, Functor.ι_orderedCechComplexDesc]
  exact A.flagObjι_flagObjDesc _ hs

/-- The summand inclusions `IntervalDiagram.flagComplexι` exhibit the degree `p` term of the flag
complex as the coproduct of the `A[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ` with `p + 1` vertices. -/
def isColimitFlagComplexCofan (A : IntervalDiagram S C) (p : ℕ) :
    IsColimit (Cofan.mk (A.flagComplex.X p)
      fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
        A.flagComplexι s.property.1 s.property.2) :=
  Cofan.IsColimit.mk _ (fun c ↦ A.flagComplexDesc fun s hs hp ↦ c.inj ⟨s, hs, hp⟩)
    (fun c s ↦ A.flagComplexι_flagComplexDesc _ s.property.1 s.property.2)
    fun c m hm ↦ A.flagComplex_hom_ext fun s hs hp ↦ by
      rw [A.flagComplexι_flagComplexDesc]
      exact hm ⟨s, hs, hp⟩

end Desc

section Map

variable [HasCoproducts.{w} C] [HasZeroMorphisms C] {A B E : IntervalDiagram S C}

/-- The map of the values on finite sets of vertices induced by a map of interval diagrams. -/
def flagFunctorMap (α : A ⟶ B) : A.flagFunctor ⟶ B.flagFunctor where
  app s := A.flagObjDesc fun hs ↦ α.app (op (flagInterval hs)) ≫ B.flagObjι hs
  naturality s t f := by
    ext hs
    simp only [flagObjι_flagObjDesc_assoc, Category.assoc, flagObjι_flagObjDesc]
    by_cases ht : t.unop.Nonempty
    · rw [flagRestrict_of_isFlag A hs _ (hs.mono (leOfHom f.unop) ht),
        flagRestrict_of_isFlag B hs _ (hs.mono (leOfHom f.unop) ht), Category.assoc,
        flagObjι_flagObjDesc, NatTrans.naturality_assoc]
    · simp [flagRestrict, ht]

@[reassoc (attr := simp)]
lemma flagObjι_flagFunctorMap_app (α : A ⟶ B) {s : (Finset (LinearExtension S))ᵒᵖ}
    (hs : IsFlag s.unop) :
    A.flagObjι hs ≫ (flagFunctorMap α).app s = α.app (op (flagInterval hs)) ≫ B.flagObjι hs :=
  A.flagObjι_flagObjDesc (fun hs ↦ α.app (op (flagInterval hs)) ≫ B.flagObjι hs) hs

@[simp]
lemma flagFunctorMap_id (A : IntervalDiagram S C) : flagFunctorMap (𝟙 A) = 𝟙 A.flagFunctor := by
  ext s : 2
  exact A.flagObj_hom_ext fun hs ↦ by simp

@[simp]
lemma flagFunctorMap_comp (α : A ⟶ B) (β : B ⟶ E) :
    flagFunctorMap (α ≫ β) = flagFunctorMap α ≫ flagFunctorMap β := by
  ext s : 2
  exact A.flagObj_hom_ext fun hs ↦ by simp

end Map

section ComplexMap

variable [Preadditive C] [HasCoproducts.{w} C] {A B E : IntervalDiagram S C}

/-- The chain map of flag complexes induced by a map of interval diagrams, acting summand by
summand (`IntervalDiagram.flagComplexι_flagComplexMap_f`). -/
def flagComplexMap (α : A ⟶ B) : A.flagComplex ⟶ B.flagComplex :=
  NatTrans.orderedCechComplexMap (flagFunctorMap α)

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexMap_f (α : A ⟶ B) {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) :
    A.flagComplexι hs hp ≫ (flagComplexMap α).f p =
      α.app (op (flagInterval hs)) ≫ B.flagComplexι hs hp := by
  simp only [flagComplexι, flagComplexMap, Category.assoc, NatTrans.ι_orderedCechComplexMap_f]
  exact flagObjι_flagFunctorMap_app_assoc α (s := op s) hs _

/-- The summand inclusion of a one-vertex flag is natural in the interval diagram. -/
@[reassoc (attr := simp)]
lemma vertexFlagι_flagComplexMap_f (α : A ⟶ B) (m : S) :
    A.vertexFlagι m ≫ (flagComplexMap α).f 0 =
      α.app (op (NonemptyInterval.pure m)) ≫ B.vertexFlagι m := by
  simp [vertexFlagι_def]

@[simp]
lemma flagComplexMap_id (A : IntervalDiagram S C) : flagComplexMap (𝟙 A) = 𝟙 A.flagComplex := by
  ext
  simp

@[simp]
lemma flagComplexMap_comp (α : A ⟶ B) (β : B ⟶ E) :
    flagComplexMap (α ≫ β) = flagComplexMap α ≫ flagComplexMap β := by
  ext
  simp

@[simp]
lemma flagComplexMap_zero : flagComplexMap (0 : A ⟶ B) = 0 := by
  ext
  simp

variable (S C) in
/-- **The flag complex, as a functor**: an interval diagram goes to its flag complex
(`IntervalDiagram.flagComplex`), and a map of interval diagrams to the induced chain map
(`IntervalDiagram.flagComplexMap`). -/
-- The body is exposed so that its values and maps are definitionally the flag complexes and the
-- maps of flag complexes (`flagComplexFunctor_obj`, `flagComplexFunctor_map`).
@[expose, simps]
def flagComplexFunctor : IntervalDiagram S C ⥤ ChainComplex C ℕ where
  obj := flagComplex
  map := flagComplexMap

instance : (flagComplexFunctor S C).PreservesZeroMorphisms where
  map_zero _ _ := flagComplexMap_zero

end ComplexMap

section Total

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteCoproducts D]
  [HasCoproducts.{w} D] {A B E : IntervalDiagram S (ChainComplex D ℕ)}

/-- The *total* of an interval diagram `A` of chain complexes (Pardon, Definition A.7.2): in degree
`n` it is the direct sum of the degree `q` terms of `A[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ` of
`S` and the degrees with `p + q = n`. It is the total complex of the flag complex, a first-quadrant
bicomplex whose column `p` collects the flags with `p + 1` vertices, so on column `p` the
differential is the alternating deletion sum plus `(-1)ᵖ` times the internal differential. -/
abbrev total (A : IntervalDiagram S (ChainComplex D ℕ)) : ChainComplex D ℕ :=
  HomologicalComplex₂.total A.flagComplex (ComplexShape.down ℕ)

/-- The chain map of totals induced by a map of interval diagrams. -/
def totalMap (α : A ⟶ B) : A.total ⟶ B.total :=
  HomologicalComplex₂.total.map (flagComplexMap α) (ComplexShape.down ℕ)

/-- The map on flag totals is the total map of the induced morphism of flag bicomplexes. -/
lemma totalMap_eq (α : A ⟶ B) :
    totalMap α = HomologicalComplex₂.total.map (flagComplexMap α) (.down ℕ) := (rfl)

/-- The chain map of totals induced by `α` acts on the summand of each flag and degree by the
component of `α`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalMap (α : A ⟶ B) (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p, q) =
      n) :
    HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) p q n h ≫ (totalMap α).f n =
      ((flagComplexMap α).f p).f q ≫
        HomologicalComplex₂.ιTotal B.flagComplex (ComplexShape.down ℕ) p q n h := by
  rw [totalMap, HomologicalComplex₂.ιTotal_map]

@[simp]
lemma totalMap_id (A : IntervalDiagram S (ChainComplex D ℕ)) : totalMap (𝟙 A) = 𝟙 A.total := by
  simp [totalMap]

@[simp]
lemma totalMap_comp (α : A ⟶ B) (β : B ⟶ E) :
    totalMap (α ≫ β) = totalMap α ≫ totalMap β := by
  simp [totalMap, HomologicalComplex₂.total.map_comp]

@[simp]
lemma totalMap_zero : totalMap (0 : A ⟶ B) = 0 := by
  rw [totalMap, flagComplexMap_zero, HomologicalComplex₂.total.map_zero]

variable (S D) in
/-- **The total of interval diagrams of chain complexes, as a functor**: an interval diagram goes
to its total (`IntervalDiagram.total`), and a map of interval diagrams to the induced chain map of
totals (`IntervalDiagram.totalMap`). Applied to a diagram of presheaves of chain complexes, after
`CategoryTheory.Functor.flip`, it forms the totals pointwise. -/
-- The body is exposed so that its values and maps are definitionally the totals and the maps of
-- totals (`totalFunctor_obj`, `totalFunctor_map`).
@[expose, simps]
def totalFunctor : IntervalDiagram S (ChainComplex D ℕ) ⥤ ChainComplex D ℕ where
  obj := total
  map := totalMap

instance : (totalFunctor S D).PreservesZeroMorphisms where
  map_zero _ _ := totalMap_zero

/-- The total of an interval diagram whose values are all zero is zero. -/
lemma isZero_total (h : ∀ I, IsZero (A.obj I)) : IsZero A.total :=
  (totalFunctor S D).map_isZero (Functor.isZero A h)

variable (S D) in
/-- **The flag total is the total complex of the flipped flag complex.** The flag total of an
interval diagram is naturally isomorphic, through the signed isomorphism
`HomologicalComplex₂.totalFlipIso`, to the total complex of the flip of its flag complex, whose
rows are the columns of the flag complex. -/
def totalFunctorIsoFlip :
    totalFunctor S D ≅ flagComplexFunctor S (ChainComplex D ℕ) ⋙
      HomologicalComplex₂.flipFunctor D (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⋙
        HomologicalComplex₂.totalFunctor D (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) :=
  (NatIso.ofComponents
    (fun A ↦ HomologicalComplex₂.totalFlipIso A.flagComplex (ComplexShape.down ℕ))
    fun α ↦ HomologicalComplex₂.total_map_flip_totalFlipIso_hom (flagComplexMap α) _).symm

@[simp]
lemma totalFunctorIsoFlip_hom_app (A : IntervalDiagram S (ChainComplex D ℕ)) :
    (totalFunctorIsoFlip S D).hom.app A =
      (HomologicalComplex₂.totalFlipIso A.flagComplex (ComplexShape.down ℕ)).inv := by
  rw [totalFunctorIsoFlip]
  rfl

@[simp]
lemma totalFunctorIsoFlip_inv_app (A : IntervalDiagram S (ChainComplex D ℕ)) :
    (totalFunctorIsoFlip S D).inv.app A =
      (HomologicalComplex₂.totalFlipIso A.flagComplex (ComplexShape.down ℕ)).hom := by
  rw [totalFunctorIsoFlip]
  rfl

end Total

section Vertex

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteCoproducts D]
  [HasCoproducts.{w} D]

/-- The inclusion of `A[m, m]` in the total of an interval diagram, as the summand of the
one-vertex flag `m`. -/
def vertexι (A : IntervalDiagram S (ChainComplex D ℕ)) (m : S) :
    A.obj (op (NonemptyInterval.pure m)) ⟶ A.total where
  f q := (A.vertexFlagι m).f q ≫
    HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 0 q q (zero_add q)
  comm' := by
    rintro _ q rfl
    rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_add,
      HomologicalComplex₂.d₂_eq _ _ 0 (ComplexShape.down_mk _ _ rfl) q (by simp),
      ← Category.assoc, ← (A.vertexFlagι m).comm]
    simp

lemma vertexι_f (A : IntervalDiagram S (ChainComplex D ℕ)) (m : S) (q : ℕ) :
    (A.vertexι m).f q = (A.vertexFlagι m).f q ≫
      HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 0 q q (zero_add q) :=
  (rfl)

/-- The inclusion of the value on a one-point interval in the total is natural in the interval
diagram. -/
@[reassoc (attr := simp)]
lemma vertexι_totalMap {A B : IntervalDiagram S (ChainComplex D ℕ)} (α : A ⟶ B) (m : S) :
    A.vertexι m ≫ totalMap α = α.app (op (NonemptyInterval.pure m)) ≫ B.vertexι m := by
  -- `vertexι` is `vertexFlagι` followed by the inclusion of column `0` in the total.
  ext q : 1
  simp only [HomologicalComplex.comp_f, vertexι, Category.assoc, ιTotal_totalMap]
  rw [← HomologicalComplex.comp_f_assoc, vertexFlagι_flagComplexMap_f,
    HomologicalComplex.comp_f_assoc]

variable (S D) in
/-- The inclusion of the value on the one-point interval `[m, m]` in the flag total, as a natural
transformation from evaluation at `[m, m]` to the total functor. -/
-- The body is exposed so that its components are definitionally the vertex inclusions
-- (`vertexNatTrans_app`).
@[expose, simps]
def vertexNatTrans (m : S) :
    (evaluation _ (ChainComplex D ℕ)).obj (op (NonemptyInterval.pure m)) ⟶ totalFunctor S D where
  app A := IntervalDiagram.vertexι A m
  naturality _ _ α := (vertexι_totalMap α m).symm

end Vertex

section Cone

/-! ### The cone on a greatest vertex

Let `T ⊆ S` be order-connected with a greatest element `m`. The *cone diagram* of an interval
diagram `A` sends an interval `[s, t]` inside `T` to `A[s, m]`, and every other interval to the
empty coproduct. It maps to `A` by the arrows `A[s, m] ⟶ A[s, t]` on the intervals in `T`, and by
zero elsewhere. Adjoining `m` to a flag does not change its value in the cone diagram, so its flag
complex is the ordered Čech complex of a cone with vertex `m`, which is chain homotopy equivalent to
its value on the one-vertex flag `m` (`CategoryTheory.Functor.orderedCechHomotopyEquivOfVertex`). -/

variable [HasCoproducts.{w} C] (A : IntervalDiagram S C) {T : Set S} {m : S}

/-- An interval lies in `T` if both of its ends do. -/
private def IsIn (T : Set S) (I : NonemptyInterval S) : Prop :=
  I.fst ∈ T ∧ I.snd ∈ T

/-- A subinterval of an interval in an order-connected set lies in it. -/
private lemma IsIn.mono (hT : T.OrdConnected) {I J : NonemptyInterval S} (h : I ≤ J)
    (hJ : IsIn T J) : IsIn T I := by
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.le_def.1 h
  exact ⟨hT.out hJ.1 hJ.2 ⟨h₁, I.fst_le_snd.trans h₂⟩,
    hT.out hJ.1 hJ.2 ⟨h₁.trans I.fst_le_snd, h₂⟩⟩

/-- Each vertex of a flag whose interval lies in an order-connected set lies in it. -/
private lemma IsIn.mem_of_mem (hT : T.OrdConnected) {σ : Finset (LinearExtension S)}
    {hσ : IsFlag σ} (h : IsIn T (flagInterval hσ)) {a : LinearExtension S} (ha : a ∈ σ) :
    ofLinearExtension a ∈ T :=
  hT.out h.1 h.2 ⟨hσ.min'_le ha, hσ.le_max' ha⟩

/-- The interval `[s, m]` with the same lower end as an interval `[s, t]` in `T`. -/
private def coneInterval (hm : IsGreatest T m) {I : NonemptyInterval S} (hI : IsIn T I) :
    NonemptyInterval S :=
  ⟨(I.fst, m), hm.2 hI.1⟩

private lemma le_coneInterval (hm : IsGreatest T m) {I : NonemptyInterval S} (hI : IsIn T I) :
    I ≤ coneInterval hm hI :=
  NonemptyInterval.le_def.2 ⟨le_rfl, hm.2 hI.2⟩

private lemma coneInterval_mono (hm : IsGreatest T m) {I J : NonemptyInterval S} (h : I ≤ J)
    (hI : IsIn T I) (hJ : IsIn T J) : coneInterval hm hI ≤ coneInterval hm hJ :=
  NonemptyInterval.le_def.2 ⟨(NonemptyInterval.le_def.1 h).1, le_rfl⟩

/-- The value of the cone diagram on an interval `I = [s, t]`: `A[s, m]` if `I` lies in `T`, and
the empty coproduct otherwise. It is a coproduct indexed by the proofs that `I` lies in `T`. -/
private abbrev coneObj (hm : IsGreatest T m) (I : NonemptyInterval S) : C :=
  propCoprod fun hI : IsIn T I ↦ A.obj (op (coneInterval hm hI))

/-- The inclusion of `A[s, m]` in the value of the cone diagram on an interval `[s, t]` in `T`. -/
private abbrev coneObjι (hm : IsGreatest T m) {I : NonemptyInterval S} (hI : IsIn T I) :
    A.obj (op (coneInterval hm hI)) ⟶ coneObj A hm I :=
  propCoprodι (fun hI : IsIn T I ↦ A.obj (op (coneInterval hm hI))) hI

/-- The *cone diagram* `[s, t] ↦ A[s, m]` on the intervals in `T`, which is the empty coproduct on
the other intervals. Its arrows between intervals in `T` are those of `A`. -/
private def cone (hT : T.OrdConnected) (hm : IsGreatest T m) : IntervalDiagram S C where
  obj I := coneObj A hm I.unop
  map {I J} f := propCoprodDesc fun hI ↦
    A.map (homOfLE (coneInterval_mono hm (leOfHom f.unop) (hI.mono hT (leOfHom f.unop)) hI)).op ≫
      coneObjι A hm (hI.mono hT (leOfHom f.unop))
  map_id I := propCoprod_hom_ext fun hI ↦ by simp
  map_comp f g := propCoprod_hom_ext fun hI ↦ by
    simp only [propCoprodι_propCoprodDesc, propCoprodι_propCoprodDesc_assoc, Category.assoc,
      ← A.map_comp_assoc, ← op_comp, homOfLE_comp]

/-- The values of the cone diagram, stated so that proofs rewrite with it instead of unfolding
`cone`. -/
private lemma cone_obj (hT : T.OrdConnected) (hm : IsGreatest T m) (I : (NonemptyInterval S)ᵒᵖ) :
    (cone A hT hm).obj I = coneObj A hm I.unop :=
  rfl

/-- The arrows of the cone diagram, stated so that proofs rewrite with it instead of unfolding
`cone`. -/
private lemma cone_map (hT : T.OrdConnected) (hm : IsGreatest T m)
    {I J : (NonemptyInterval S)ᵒᵖ} (f : I ⟶ J) :
    (cone A hT hm).map f = propCoprodDesc fun hI ↦
      A.map (homOfLE (coneInterval_mono hm (leOfHom f.unop) (hI.mono hT (leOfHom f.unop)) hI)).op ≫
        coneObjι A hm (hI.mono hT (leOfHom f.unop)) :=
  rfl

private lemma coneObjι_cone_map (hT : T.OrdConnected) (hm : IsGreatest T m)
    {I J : NonemptyInterval S} (h : I ≤ J) (hJ : IsIn T J) :
    coneObjι A hm hJ ≫ (cone A hT hm).map (homOfLE h).op =
      A.map (homOfLE (coneInterval_mono hm h (hJ.mono hT h) hJ)).op ≫
        coneObjι A hm (hJ.mono hT h) := by
  rw [cone_map]
  exact propCoprodι_propCoprodDesc _ _

/-- The map `A[s, m] ⟶ A[s, t]` from the cone diagram to `A`, which is zero on the intervals not
in `T`. -/
private def coneπ (hT : T.OrdConnected) (hm : IsGreatest T m) : cone A hT hm ⟶ A where
  app I := propCoprodDesc fun hI ↦ A.map (homOfLE (le_coneInterval hm hI)).op
  naturality I J f := by
    dsimp only [cone_obj, cone_map]
    exact propCoprod_hom_ext fun hI ↦ by
      simp only [propCoprodι_propCoprodDesc_assoc, propCoprodι_propCoprodDesc, Category.assoc,
        ← A.map_comp]
      -- Morphisms between intervals are unique.
      exact congrArg A.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private lemma coneObjι_coneπ_app (hT : T.OrdConnected) (hm : IsGreatest T m)
    {I : NonemptyInterval S} (hI : IsIn T I) :
    coneObjι A hm hI ≫ (coneπ A hT hm).app (op I) = A.map (homOfLE (le_coneInterval hm hI)).op := by
  simp [coneπ]

/-- A flag with all its vertices below `m` stays a flag when `m` is adjoined. -/
private lemma IsFlag.insert_of_le {σ : Finset (LinearExtension S)} (hσ : IsFlag σ)
    (h : ∀ a ∈ σ, ofLinearExtension a ≤ m) : IsFlag (insert (toLinearExtension m) σ) where
  nonempty := insert_nonempty _ _
  total a ha b hb := by
    rw [mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (by rw [ha, hb])
    · exact Or.inr (by simpa [ha] using h b hb)
    · exact Or.inl (by simpa [hb] using h a ha)
    · exact hσ.total a ha b hb

/-- The cone diagram vanishes on a set of vertices none of whose flag intervals lies in `T`. -/
private lemma isZero_cone_flagObj [HasZeroMorphisms C] (hT : T.OrdConnected)
    (hm : IsGreatest T m) {τ : Finset (LinearExtension S)}
    (hτ : ∀ hτ : IsFlag τ, ¬ IsIn T (flagInterval hτ)) : IsZero ((cone A hT hm).flagObj τ) :=
  (IsZero.iff_id_eq_zero _).2 (flagObj_hom_ext _ fun h ↦
    IsZero.eq_of_src (by rw [cone_obj]; exact isZero_propCoprod (hτ h)) _ _)

/-- Adjoining `m` to a flag `σ` in `T` does not lower its least vertex. -/
private lemma flagInterval_insert_fst (hm : IsGreatest T m) {σ : Finset (LinearExtension S)}
    {hσ : IsFlag σ} (hI : IsIn T (flagInterval hσ))
    (hins : IsFlag (insert (toLinearExtension m) σ)) :
    (flagInterval hins).fst = (flagInterval hσ).fst := by
  refine le_antisymm (NonemptyInterval.le_def.1
    (flagInterval_mono hins hσ (subset_insert _ _))).1 ?_
  rcases mem_insert.1 (min'_mem _ hins.nonempty) with h | h
  · rw [flagInterval_fst (s := insert _ σ), h]
    simpa using hm.2 hI.1
  · exact hσ.min'_le h

/-- Adjoining `m` to a flag `σ` in `T` gives a flag in `T`. -/
private lemma IsIn.flagInterval_insert (hT : T.OrdConnected) (hm : IsGreatest T m)
    {σ : Finset (LinearExtension S)} {hσ : IsFlag σ} (hI : IsIn T (flagInterval hσ))
    (hins : IsFlag (insert (toLinearExtension m) σ)) : IsIn T (flagInterval hins) := by
  refine ⟨flagInterval_insert_fst hm hI hins ▸ hI.1, ?_⟩
  rcases mem_insert.1 (max'_mem _ hins.nonempty) with h | h
  · rw [flagInterval_snd (s := insert _ σ), h]
    simpa using hm.1
  · exact hI.mem_of_mem hT h

variable [HasZeroMorphisms C]

/-- Restricting the cone diagram from `σ ∪ {m}` to a nonempty set `σ` of vertices is an
isomorphism. If `σ` is a flag in `T`, both have the value `A[σ₀, m]`; otherwise neither is a flag in
`T`, and both values vanish. -/
private lemma isIso_cone_flagFunctor_map (hT : T.OrdConnected) (hm : IsGreatest T m)
    (σ : Finset (LinearExtension S)) (hσ : σ.Nonempty) :
    IsIso ((cone A hT hm).flagFunctor.map
      (homOfLE (subset_insert (toLinearExtension m) σ)).op) := by
  by_cases h : ∃ hσ' : IsFlag σ, IsIn T (flagInterval hσ')
  · obtain ⟨hσ', hI⟩ := h
    have hins := hσ'.insert_of_le fun a ha ↦ hm.2 (hI.mem_of_mem hT ha)
    have hle := flagInterval_mono hins hσ' (subset_insert _ _)
    have hfst := flagInterval_insert_fst hm hI hins
    have hI' := hI.flagInterval_insert hT hm hins
    have : IsIso (homOfLE (coneInterval_mono hm hle (hI'.mono hT hle) hI')) :=
      homOfLE_isIso_of_eq _ (NonemptyInterval.ext (Prod.ext hfst.symm rfl))
    have : IsIso (coneObjι A hm hI') := isIso_propCoprodι _ hI'
    have : IsIso (coneObjι A hm (hI'.mono hT hle)) := isIso_propCoprodι _ _
    have : IsIso ((cone A hT hm).map (homOfLE hle).op) := by
      dsimp only [cone_obj]
      exact IsIso.of_isIso_fac_left (coneObjι_cone_map A hT hm hle hI')
    have w : (cone A hT hm).flagObjι hins ≫
        (cone A hT hm).flagFunctor.map (homOfLE (subset_insert (toLinearExtension m) σ)).op =
          (cone A hT hm).map (homOfLE hle).op ≫ (cone A hT hm).flagObjι hσ' := by
      rw [flagObjι_flagObjDesc, flagRestrict_of_isFlag _ hins _ hσ']
    exact IsIso.of_isIso_fac_left w
  · simp only [not_exists] at h
    refine IsZero.isIso (isZero_cone_flagObj A hT hm fun hτ hτI ↦ ?_)
      (isZero_cone_flagObj A hT hm h) _
    exact h (hτ.mono (subset_insert _ _) hσ)
      (hτI.mono hT (flagInterval_mono hτ _ (subset_insert _ _)))

end Cone


section CoconeDesc

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{w} D]
  {A : IntervalDiagram S (ChainComplex D ℕ)}

/-- For a cocone `c` over an interval diagram `A` of chain complexes, the chain map from column `0`
of the flag complex, the coproduct of the values `A[s, s]` of the one-vertex flags, to the cocone
point, given on each summand by the leg of `c`. -/
def flagComplexDescCocone (c : Cocone A) : A.flagComplex.X 0 ⟶ c.pt :=
  A.flagComplexDesc fun _ hs _ ↦ c.ι.app (op (flagInterval hs))

/-- On the summand `A[s, s]` of a one-vertex flag `s`, the map of column `0` given by the legs of a
cocone is the leg at `[s, s]`. -/
@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexDescCocone (c : Cocone A)
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = 0 + 1) :
    A.flagComplexι hs hp ≫ flagComplexDescCocone c = c.ι.app (op (flagInterval hs)) :=
  A.flagComplexι_flagComplexDesc _ hs hp

/-- On the summand `A[m, m]` of the one-vertex flag `m`, the map of column `0` given by the legs of
a cocone is the leg at `[m, m]`. -/
@[reassoc (attr := simp)]
lemma vertexFlagι_flagComplexDescCocone (c : Cocone A) (m : S) :
    A.vertexFlagι m ≫ flagComplexDescCocone c = c.ι.app (op (NonemptyInterval.pure m)) := by
  rw [vertexFlagι_def, Category.assoc, flagComplexι_flagComplexDescCocone, Cocone.w]

/-- The legs of a cocone kill the boundaries of the two-vertex flags: on the summand `A[s₀, s₁]`
the differential is the difference of the arrows to `A[s₁, s₁]` and `A[s₀, s₀]`, which the legs
send to the same map. -/
@[reassoc (attr := simp)]
lemma flagComplex_d_flagComplexDescCocone (c : Cocone A) :
    A.flagComplex.d 1 0 ≫ flagComplexDescCocone c = 0 := by
  refine A.flagComplex_hom_ext fun s hs hp ↦ ?_
  simp only [A.flagComplexι_d_assoc hs hp, Preadditive.sum_comp, Preadditive.zsmul_comp,
    Category.assoc, flagComplexι_flagComplexDescCocone, Cocone.w, comp_zero]
  rw [sum_coe_sort s fun i ↦ (-1 : ℤ) ^ #{j ∈ s | j < i} • c.ι.app (op (flagInterval hs)),
    sum_neg_one_pow_card_filter_lt_zsmul_eq_zero_of_card_eq_two hp]

variable [HasFiniteCoproducts D]

/-- **The map from the total to the point of a cocone.** A cocone `c` over an interval diagram `A`
of chain complexes induces a chain map `Tot A ⟶ c.pt`, the augmentation of the total complex
(`HomologicalComplex₂.totalAugmentation`) by the map of column `0` given by the legs of `c`. On the
summand `A[s, s]` of a one-vertex flag `s` it is the leg of `c` at `[s, s]`
(`IntervalDiagram.flagComplexι_f_ιTotal_totalDesc_f`), and it vanishes on the summands of the flags
with at least two vertices (`IntervalDiagram.ιTotal_totalDesc_f_succ`). -/
def totalDesc (c : Cocone A) : A.total ⟶ c.pt :=
  HomologicalComplex₂.totalAugmentation A.flagComplex (flagComplexDescCocone c)
    (flagComplex_d_flagComplexDescCocone c)

/-- The map from the total to the point of a cocone is the augmentation of the total complex by the
map of column `0` given by the legs of the cocone. -/
lemma totalDesc_def (c : Cocone A) :
    totalDesc c = HomologicalComplex₂.totalAugmentation A.flagComplex (flagComplexDescCocone c)
      (flagComplex_d_flagComplexDescCocone c) :=
  (rfl)

/-- Composing the map from the total to the point of a cocone with a chain map `f` out of the point
gives the map induced by the extended cocone. -/
@[reassoc]
lemma totalDesc_comp (c : Cocone A) {X : ChainComplex D ℕ} (f : c.pt ⟶ X) :
    totalDesc c ≫ f = totalDesc (c.extend f) := by
  rw [totalDesc_def, totalDesc_def, HomologicalComplex₂.totalAugmentation_comp]
  congr 1
  exact A.flagComplex_hom_ext fun s hs hp ↦ by simp

/-- The map from the total to the point of a cocone `c` over `B`, precomposed with the map of totals
induced by `α : A ⟶ B`, is the map induced by the cocone over `A` obtained by precomposing `c` with
`α`. -/
@[reassoc]
lemma totalMap_totalDesc {B : IntervalDiagram S (ChainComplex D ℕ)} (α : A ⟶ B) (c : Cocone B) :
    totalMap α ≫ totalDesc c = totalDesc ((Cocone.precompose α).obj c) := by
  rw [totalMap, totalDesc_def, totalDesc_def, HomologicalComplex₂.total_map_totalAugmentation]
  congr 1
  exact A.flagComplex_hom_ext fun s hs hp ↦ by simp

/-- On the summand `A[s, s]` of a one-vertex flag `s`, the map from the total to the point of a
cocone is the leg of the cocone. -/
@[reassoc (attr := simp)]
lemma flagComplexι_f_ιTotal_totalDesc_f (c : Cocone A) {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = 0 + 1) (q : ℕ) :
    (A.flagComplexι hs hp).f q ≫
        HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
          (totalDesc c).f q =
      (c.ι.app (op (flagInterval hs))).f q := by
  rw [totalDesc_def, HomologicalComplex₂.ιTotal_totalAugmentation_f_zero,
    ← HomologicalComplex.comp_f, flagComplexι_flagComplexDescCocone]

/-- The map from the total to the point of a cocone vanishes on the columns `p + 1` of the flag
complex, the summands of the flags with at least two vertices. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalDesc_f_succ (c : Cocone A) (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p + 1, q) = n) :
    HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) (p + 1) q n h ≫
        (totalDesc c).f n = 0 :=
  HomologicalComplex₂.ιTotal_totalAugmentation_f_succ _ _ _ p q n h

/-- The map from the total to the point of a cocone restricts on the value `A[m, m]` of a
one-point interval to the leg of the cocone. -/
@[reassoc (attr := simp)]
lemma vertexι_totalDesc (c : Cocone A) (m : S) :
    A.vertexι m ≫ totalDesc c = c.ι.app (op (NonemptyInterval.pure m)) := by
  ext q : 1
  rw [HomologicalComplex.comp_f, vertexι_f, vertexFlagι_def, HomologicalComplex.comp_f]
  simp only [Category.assoc, flagComplexι_f_ιTotal_totalDesc_f]
  rw [← HomologicalComplex.comp_f, Cocone.w]

end CoconeDesc

section Abelian

variable {D : Type u} [Category.{v} D] [Abelian D] [HasCoproducts.{w} D] [Finite S]
  {A B : IntervalDiagram S (ChainComplex D ℕ)}

/-- A map of interval diagrams which is a quasi-isomorphism on every interval is a
quasi-isomorphism on every column of the flag complexes. -/
lemma quasiIso_flagComplexMap_f (α : A ⟶ B) [∀ I, QuasiIso (α.app I)] (p : ℕ) :
    QuasiIso ((flagComplexMap α).f p) := by
  have : Fintype (LinearExtension S) := Fintype.ofFinite _
  have (s : Finset (LinearExtension S)) : QuasiIso ((flagFunctorMap α).app (op s)) :=
    HomologicalComplex.quasiIso_of_isColimit_cofan (coproductIsCoproduct _)
      (coproductIsCoproduct _) (fun h : ULift.{w} (PLift (IsFlag s)) ↦
        α.app (op (flagInterval h.down.down))) _
      fun h ↦ flagObjι_flagFunctorMap_app α (s := op s) h.down.down
  exact HomologicalComplex.quasiIso_of_isColimit_cofan
    (A.flagFunctor.isColimitOrderedCechComplexCofan p)
    (B.flagFunctor.isColimitOrderedCechComplexCofan p)
    (fun s : {s : Finset (LinearExtension S) // #s = p + 1} ↦ (flagFunctorMap α).app (op s.val)) _
    fun s ↦ NatTrans.ι_orderedCechComplexMap_f (flagFunctorMap α) s

/-- **A map of interval diagrams which is a quasi-isomorphism on every interval induces a
quasi-isomorphism of totals** (Pardon, Lemma A.7.4). On a finite poset, a map of interval diagrams
of chain complexes in an abelian category which is a quasi-isomorphism on every interval induces a
quasi-isomorphism of their totals. -/
theorem quasiIso_totalMap (α : A ⟶ B) [∀ I, QuasiIso (α.app I)] : QuasiIso (totalMap α) := by
  -- The rows of the flipped bicomplexes are the columns of the flag complexes.
  let ψ : HomologicalComplex₂.flip A.flagComplex ⟶ HomologicalComplex₂.flip B.flagComplex :=
    (HomologicalComplex₂.flipFunctor D _ _).map (flagComplexMap α)
  have hψ : QuasiIso (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) :=
    HomologicalComplex₂.quasiIso_total_map_of_rows ψ fun q ↦ quasiIso_flagComplexMap_f α q
  have hcomm :
      (HomologicalComplex₂.totalFlipIso A.flagComplex (ComplexShape.down ℕ)).hom ≫ totalMap α =
        HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ) ≫
          (HomologicalComplex₂.totalFlipIso B.flagComplex (ComplexShape.down ℕ)).hom :=
    (HomologicalComplex₂.total_map_flip_totalFlipIso_hom (flagComplexMap α) _).symm
  rw [← quasiIso_iff_comp_left
      (HomologicalComplex₂.totalFlipIso A.flagComplex (ComplexShape.down ℕ)).hom, hcomm]
  infer_instance

section Vertex

variable {T : Set S} {m : S}

omit [Finite S] in
/-- The map from the cone diagram to `A` is a quasi-isomorphism on every interval: on an interval
`[s, t]` in `T` it is the arrow `A[s, m] ⟶ A[s, t]`, and on the other intervals its source vanishes
and its target is acyclic. -/
private lemma quasiIso_coneπ_app (A : IntervalDiagram S (ChainComplex D ℕ))
    (hT : T.OrdConnected) (hm : IsGreatest T m)
    (hA₀ : ∀ I : NonemptyInterval S, ¬ (I.fst ∈ T ∧ I.snd ∈ T) → (A.obj (op I)).Acyclic)
    (hA : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst → J.fst ∈ T → J.snd ∈ T →
      QuasiIso (A.map (homOfLE h).op)) (I : (NonemptyInterval S)ᵒᵖ) :
    QuasiIso ((coneπ A hT hm).app I) := by
  by_cases hI : IsIn T I.unop
  · have : IsIso (coneObjι A hm hI) := isIso_propCoprodι _ hI
    have := hA (le_coneInterval hm hI) rfl hI.1 hm.1
    refine (quasiIso_iff_comp_left (coneObjι A hm hI) ((coneπ A hT hm).app I)).1 ?_
    rw [coneObjι_coneπ_app]
    infer_instance
  · have h₀ := HomologicalComplex.acyclic_of_isZero ((cone A hT hm).obj I)
      (by rw [cone_obj]; exact isZero_propCoprod hI)
    exact ⟨fun i ↦ (quasiIsoAt_iff_exactAt _ i (h₀ i)).2 (hA₀ I.unop hI i)⟩

omit [Finite S] in
/-- The inclusion of `A[m, m]` in the total of the cone diagram is a quasi-isomorphism: the flag
complex of the cone diagram is the ordered Čech complex of a cone with vertex `m`. -/
private lemma quasiIso_cone_vertexι (A : IntervalDiagram S (ChainComplex D ℕ))
    (hT : T.OrdConnected) (hm : IsGreatest T m) : QuasiIso ((cone A hT hm).vertexι m) := by
  let e := (cone A hT hm).flagFunctor.orderedCechHomotopyEquivOfVertex (toLinearExtension m)
    (isIso_cone_flagFunctor_map A hT hm)
  have hT' := HomologicalComplex₂.quasiIso_totalAugmentation_of_rows e.hom fun q ↦
    ((HomologicalComplex.eval D (ComplexShape.down ℕ) q).mapHomotopyEquiv e).quasiIso_hom
  -- Through the augmentation, `vertexι` is the inclusion of `A[m, m]` in the value on the flag `m`.
  have hid : (cone A hT hm).vertexι m ≫ HomologicalComplex₂.totalAugmentation
      (cone A hT hm).flagComplex _
        (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom _ e.hom) =
        (cone A hT hm).map (homOfLE (flagInterval_singleton_toLinearExtension m).le).op ≫
          (cone A hT hm).flagObjι (IsFlag.singleton (toLinearExtension m)) := by
    ext q : 1
    rw [HomologicalComplex.comp_f, vertexι_f, vertexFlagι_def, Category.assoc,
      HomologicalComplex₂.ιTotal_totalAugmentation_f_zero, ← HomologicalComplex.comp_f]
    congr 1
    rw [flagComplexι, Category.assoc, Category.assoc,
      Functor.orderedCechComplexι_orderedCechHomotopyEquivOfVertex_hom_f_zero_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have := homOfLE_isIso_of_eq (flagInterval_singleton_toLinearExtension m).le
    (flagInterval_singleton_toLinearExtension m)
  rw [← quasiIso_iff_comp_right _ (HomologicalComplex₂.totalAugmentation
    (cone A hT hm).flagComplex _
      (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom _ e.hom)), hid]
  infer_instance

/-- **The value at a greatest vertex computes the total** (Pardon, Lemma A.7.3, relative to an
order-connected subset). Let `S` be a finite poset, `T ⊆ S` an order-connected subset with a
greatest element `m`, and `A` an interval diagram of chain complexes on `S` which is acyclic on
the intervals `[s, t]` not contained in `T` and whose arrows `A[s, t] ⟶ A[s, t']` shrinking an
interval in `T` at its upper end are quasi-isomorphisms. Then the inclusion of `A[m, m]` in the
total of `A`, as the summand of the one-vertex flag `m`, is a quasi-isomorphism. -/
theorem quasiIso_vertexι (A : IntervalDiagram S (ChainComplex D ℕ)) (hT : T.OrdConnected)
    (hm : IsGreatest T m)
    (hA₀ : ∀ I : NonemptyInterval S, ¬ (I.fst ∈ T ∧ I.snd ∈ T) → (A.obj (op I)).Acyclic)
    (hA : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst → J.fst ∈ T → J.snd ∈ T →
      QuasiIso (A.map (homOfLE h).op)) : QuasiIso (A.vertexι m) := by
  -- The cone diagram maps to `A` by quasi-isomorphisms, and the value at `m` computes its total.
  have := quasiIso_coneπ_app A hT hm hA₀ hA
  have := quasiIso_totalMap (coneπ A hT hm)
  have := quasiIso_cone_vertexι A hT hm
  rw [← quasiIso_iff_comp_left ((coneπ A hT hm).app (op (NonemptyInterval.pure m))),
    ← vertexι_totalMap]
  infer_instance

/-- **The top value of an interval diagram computes its total** (Pardon, Lemma A.7.3). Let `S` be a
finite poset with a greatest element `⊤`, and let `A` be an interval diagram of chain complexes on
`S` whose arrows `A[s, t] ⟶ A[s, t']` shrinking an interval at its upper end are
quasi-isomorphisms. Then the inclusion of `A[⊤, ⊤]` in the total of `A` is a quasi-isomorphism. -/
theorem quasiIso_vertexι_top [OrderTop S] (A : IntervalDiagram S (ChainComplex D ℕ))
    (hA : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst →
      QuasiIso (A.map (homOfLE h).op)) : QuasiIso (A.vertexι ⊤) :=
  quasiIso_vertexι A Set.ordConnected_univ isGreatest_univ
    (fun _ h ↦ (h ⟨Set.mem_univ _, Set.mem_univ _⟩).elim) fun _ _ h h' _ _ ↦ hA h h'

end Vertex

end Abelian

end IntervalDiagram

end TauCeti
