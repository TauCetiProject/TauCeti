/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Isomorphism
public import TauCeti.ModelTheory.BackAndForth.AllLevels
public import TauCeti.ModelTheory.BackAndForth.ChainLimit
public import TauCeti.ModelTheory.BackAndForth.ExtensionSpectrum

/-!
# Back-and-forth levels of relational configurations

For a relational language `L` and an ordinal `α`, two configurations on a carrier `V` are
`α`-equivalent when the empty tuples of their decoded structures are back-and-forth equivalent at
depth `α`. This is the setoid `TauCeti.RelationalConfiguration.bfEquivSetoid L V α`. The levels
decrease as `α` grows, each one is coarser than isomorphism, and on a countable carrier their
intersection over all ordinals is isomorphism, by Scott's back-and-forth argument.

On a countable carrier, in a vocabulary with countably many relation symbols of each arity, every
countable level is Borel: back-and-forth equivalence of any two tuples at a depth `α < ω₁` is a
Borel condition on the pair of configurations. Level zero is a countable conjunction of atomic
tests, a successor quantifies over the countably many one-point extensions, and a limit below
`ω₁` is a countable conjunction of earlier levels. These levels stratify isomorphism into Borel
equivalence relations, which is what descriptive dichotomies such as Silver's theorem consume when
counting the countable models of an infinitary sentence.

## Main definitions

* `TauCeti.RelationalConfiguration.bfEquivSetoid L V α` — back-and-forth equivalence at depth `α`
  of the decoded structures, as a setoid on the configurations on `V`.

## Main results

* `TauCeti.RelationalConfiguration.bfEquivSetoid_anti` — the levels decrease with `α`;
* `TauCeti.RelationalConfiguration.bfEquivSetoid_lift` — lifting `α` across universes leaves
  `bfEquivSetoid` unchanged;
* `TauCeti.RelationalConfiguration.comap_bfEquivSetoid_eq_comap_bfTupleSetoid` — restricting
  `bfEquivSetoid` to a set of configurations pulls back the arity-`0` `bfTupleSetoid`;
* `TauCeti.RelationalConfiguration.finite_quotient_bfEquivSetoid_natCast` — with finitely many
  relation symbols, each finite level has finitely many classes;
* `TauCeti.RelationalConfiguration.isoSetoid_le_bfEquivSetoid` — isomorphic configurations are
  equivalent at every level;
* `Equiv.bfEquivSetoid_encodeVia_iff` — encodings of two structures on a common carrier are
  `α`-equivalent exactly when the structures are;
* `TauCeti.RelationalConfiguration.isoSetoid_iff_bfEquivSetoid_of_isEmpty` — on an empty carrier,
  every back-and-forth level coincides with isomorphism;
* `TauCeti.RelationalConfiguration.isoSetoid_iff_forall_bfEquivSetoid` — on a countable carrier,
  isomorphism is equivalence at every level;
* `TauCeti.RelationalConfiguration.measurableSet_setOf_bfEquiv` and
  `TauCeti.RelationalConfiguration.measurableSet_setOf_bfEquivSetoid` — below `ω₁`, back-and-forth
  equivalence of tuples, and hence each level, has Borel graph;
* `TauCeti.RelationalConfiguration.exists_limit_of_bfEquiv_chain` — a chain of configurations on
  `ℕ` whose consecutive members are equivalent at depth `α i + ω`, for a monotone `α`, has a limit
  configuration equivalent to its `i`-th member at depth `α i`.

## References

* David Marker, *Lectures on Infinitary Model Theory*, the chapter on the space of countable
  models.
* Antonio Montalbán, *Computable Structure Theory: Beyond the Arithmetic*, Chapter XII.
* The back-and-forth setoid on codes also appears in Cameron Freer's
  `cameronfreer/infinitary-logic`, `InfinitaryLogic/ModelTheory/MorleyCounting.lean`.
-/

public section

universe u v w w' w'' o o'

open FirstOrder FirstOrder.Language

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

/-- Below `ω₁`, on a countable carrier and in a vocabulary with countably many relation symbols of
each arity, back-and-forth equivalence at depth `α` of two fixed tuples is a Borel condition on the
pair of decoded configurations. -/
theorem measurableSet_setOf_bfEquiv [Countable V] [∀ n, Countable (L.Relations n)]
    {α : Ordinal.{o}} (hα : α < Ordinal.omega 1) {n : ℕ} (a b : Fin n → V) :
    MeasurableSet {p : RelationalConfiguration L V × RelationalConfiguration L V |
      @BFEquiv L _ V V p.1.toStructure p.2.toStructure α n a b} := by
  rw [measurableSet_setOfPred]
  induction α using Ordinal.limitRecOn generalizing n with
  | zero =>
    -- Level zero: agreement on the countably many atomic tests.
    simp only [BFEquiv.zero, sameAtomicType_def]
    refine Measurable.forall fun i => ?_
    cases i with
    | eq i j =>
      simp only [AtomicIdx.holds_eq]
      exact measurable_const
    | rel r f =>
      simp only [AtomicIdx.holds_rel, toStructure_relMap]
      exact (((measurable_eval _).comp measurable_fst).eq_const true).iff
        (((measurable_eval _).comp measurable_snd).eq_const true)
  | add_one α ih =>
    -- Successor: the previous level and both extension clauses, over countably many points.
    have hα' : α < Ordinal.omega 1 := (Order.lt_add_one_iff.mpr le_rfl).trans hα
    simp only [BFEquiv.add_one]
    exact (ih hα' a b).and ((Measurable.forall fun x => Measurable.exists fun y =>
      ih hα' _ _).and (Measurable.forall fun y => Measurable.exists fun x => ih hα' _ _))
  | limit α hlim ih =>
    -- Limit below `ω₁`: a conjunction over the countably many smaller levels.
    have : Countable (Set.Iio α) := (Cardinal.countable_Iio_of_lt_omega_one hα).to_subtype
    simp only [BFEquiv.limit hlim]
    have h := Measurable.forall (ι := Set.Iio α) fun β => ih β.val β.property
        (β.property.trans hα) a b
    simpa only [Subtype.forall, Set.mem_Iio] using h

variable (L V) in
/-- Back-and-forth equivalence at depth `α`, as a setoid on the configurations on `V`: two
configurations are related when the empty tuples of their decoded structures are back-and-forth
equivalent at depth `α`. -/
def bfEquivSetoid (α : Ordinal.{o}) : Setoid (RelationalConfiguration L V) where
  r c d := @BFEquiv L _ V V c.toStructure d.toStructure α 0 Fin.elim0 Fin.elim0
  iseqv :=
    { refl c := @BFEquiv.refl L _ V c.toStructure 0 α Fin.elim0
      symm {c d} h := @BFEquiv.symm L _ V V c.toStructure d.toStructure 0 Fin.elim0 Fin.elim0 α h
      trans {c d e} h h' := @BFEquiv.trans L _ V V V c.toStructure d.toStructure e.toStructure
        0 Fin.elim0 Fin.elim0 Fin.elim0 α h h' }

/-- Two configurations are `α`-equivalent exactly when the empty tuples of their decoded
structures are back-and-forth equivalent at depth `α`. -/
theorem bfEquivSetoid_apply {α : Ordinal.{o}} {c d : RelationalConfiguration L V} :
    bfEquivSetoid L V α c d ↔
      @BFEquiv L _ V V c.toStructure d.toStructure α 0 Fin.elim0 Fin.elim0 :=
  Iff.rfl

/-- Restricting `bfEquivSetoid L V α` to a set `C` of configurations coincides with pulling back
the arity-`0` `bfTupleSetoid` of the decoded structures along `c ↦ ⟨c, Fin.elim0⟩`. -/
theorem comap_bfEquivSetoid_eq_comap_bfTupleSetoid (C : Set (RelationalConfiguration L V))
    (α : Ordinal.{o}) :
    (bfEquivSetoid L V α).comap (Subtype.val : C → _) =
      (@bfTupleSetoid L _ C (fun _ => V) (fun c => c.val.toStructure) α 0).comap
        fun c => ⟨c, Fin.elim0⟩ :=
  Setoid.ext fun c d => by
    simp only [Setoid.comap_rel]
    exact bfEquivSetoid_apply.trans (@bfTupleSetoid_apply L _ C (fun _ => V)
      (fun c => c.val.toStructure) α 0 ⟨c, Fin.elim0⟩ ⟨d, Fin.elim0⟩).symm

/-- The back-and-forth levels decrease: equivalence at a level implies equivalence at every lower
level. -/
theorem bfEquivSetoid_anti : Antitone (bfEquivSetoid L V : Ordinal.{o} → _) :=
  fun α β hαβ c d h =>
    @BFEquiv.mono L _ V V c.toStructure d.toStructure 0 Fin.elim0 Fin.elim0 α β h hαβ

/-- A single back-and-forth class at depth `β` meets exactly one class at each depth
`α ≤ β`, even when it meets many isomorphism classes. -/
theorem mk_quotient_comap_bfEquivSetoid_bfClass (c : RelationalConfiguration L V)
    {α β : Ordinal.{o}} (h : α ≤ β) :
    Cardinal.mk (Quotient ((bfEquivSetoid L V α).comap
      (Subtype.val : {d | bfEquivSetoid L V β c d} → _))) = 1 := by
  let K := {d | bfEquivSetoid L V β c d}
  have : Nonempty (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : K → _))) :=
    ⟨Quotient.mk _ ⟨c, (bfEquivSetoid L V β).refl c⟩⟩
  have : Subsingleton (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : K → _))) := by
    apply Quotient.subsingleton_iff.mpr
    apply top_unique
    intro x y _
    exact bfEquivSetoid_anti h ((bfEquivSetoid L V β).trans'
      ((bfEquivSetoid L V β).symm' x.property) y.property)
  exact Cardinal.mk_eq_one _

/-- Lifting the ordinal depth across universes does not change `bfEquivSetoid`. -/
@[simp]
theorem bfEquivSetoid_lift (α : Ordinal.{o}) :
    bfEquivSetoid L V (Ordinal.lift.{o'} α) = bfEquivSetoid L V α := by
  ext c d
  exact @BFEquiv.lift L _ V V c.toStructure d.toStructure 0 α Fin.elim0 Fin.elim0

/-- In a language with finitely many relation symbols, each finite back-and-forth level has
finitely many classes of configurations. -/
theorem finite_quotient_bfEquivSetoid_natCast [Finite (Σ n, L.Relations n)] (k : ℕ) :
    Finite (Quotient (bfEquivSetoid L V (k : Ordinal.{o}))) := by
  have := @finite_quotient_bfTupleSetoid_natCast L _ (Set.univ : Set (RelationalConfiguration L V))
    (fun _ => V) (fun c => c.val.toStructure) _ k 0
  -- Restricted to `Set.univ`, the level is a pullback of the arity-`0` `bfTupleSetoid`.
  have : Finite (Quotient ((bfEquivSetoid L V (k : Ordinal.{o})).comap
      (Subtype.val : ↥(Set.univ : Set (RelationalConfiguration L V)) → _))) := by
    rw [comap_bfEquivSetoid_eq_comap_bfTupleSetoid]
    exact Finite.of_equiv _ (Setoid.comapQuotientEquiv _ _).symm
  exact (Quotient.congr (Equiv.Set.univ _) fun _ _ => Setoid.comap_rel ..).finite_iff.mp this

/-- Isomorphic configurations are equivalent at every back-and-forth level. -/
theorem isoSetoid_le_bfEquivSetoid (α : Ordinal.{o}) : isoSetoid L V ≤ bfEquivSetoid L V α :=
  fun c d hcd => by
    obtain ⟨e⟩ := isoSetoid_apply.mp hcd
    have h := @Language.Equiv.bfEquiv L _ V V c.toStructure d.toStructure e α 0 Fin.elim0
    rwa [Subsingleton.elim (e ∘ Fin.elim0) Fin.elim0] at h

/-- Structures transported to a common carrier have `α`-equivalent encodings exactly when their
empty tuples are back-and-forth equivalent at depth `α`, whatever their universes. -/
theorem _root_.Equiv.bfEquivSetoid_encodeVia_iff {M : Type w'} {N : Type w''} [L.Structure M]
    [L.Structure N] (e : M ≃ V) (f : N ≃ V) {α : Ordinal.{o}} :
    bfEquivSetoid L V α (e.encodeVia (L := L)) (f.encodeVia (L := L)) ↔
      BFEquiv (L := L) α 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  set S := (e.encodeVia (L := L)).toStructure
  set T := (f.encodeVia (L := L)).toStructure
  obtain ⟨E⟩ := e.nonempty_equiv_encodeVia (L := L)
  obtain ⟨F⟩ := f.nonempty_equiv_encodeVia (L := L)
  have hE : @BFEquiv L _ M V _ S α 0 Fin.elim0 Fin.elim0 := by
    have h := @Language.Equiv.bfEquiv L _ M V _ S E α 0 Fin.elim0
    rwa [Subsingleton.elim (E ∘ Fin.elim0) Fin.elim0] at h
  have hF : @BFEquiv L _ N V _ T α 0 Fin.elim0 Fin.elim0 := by
    have h := @Language.Equiv.bfEquiv L _ N V _ T F α 0 Fin.elim0
    rwa [Subsingleton.elim (F ∘ Fin.elim0) Fin.elim0] at h
  rw [bfEquivSetoid_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact @BFEquiv.trans L _ M V N _ S _ 0 Fin.elim0 Fin.elim0 Fin.elim0 α hE
      (@BFEquiv.trans L _ V V N S T _ 0 Fin.elim0 Fin.elim0 Fin.elim0 α h
        (@BFEquiv.symm L _ N V _ T 0 Fin.elim0 Fin.elim0 α hF))
  · exact @BFEquiv.trans L _ V M V S _ T 0 Fin.elim0 Fin.elim0 Fin.elim0 α
      (@BFEquiv.symm L _ M V _ S 0 Fin.elim0 Fin.elim0 α hE)
      (@BFEquiv.trans L _ M N V _ _ T 0 Fin.elim0 Fin.elim0 Fin.elim0 α h hF)

/-- On an empty carrier, configurations that agree at back-and-forth level zero are equal. -/
theorem eq_of_bfEquivSetoid_zero [IsEmpty V] {c d : RelationalConfiguration L V}
    (h : bfEquivSetoid L V (0 : Ordinal.{o}) c d) : c = d := by
  have h0 := (@sameAtomicType_def L 0 V V c.toStructure d.toStructure _ Fin.elim0 Fin.elim0).mp
    ((@BFEquiv.zero L _ V V c.toStructure d.toStructure 0 Fin.elim0 Fin.elim0).mp h)
  ext a
  induction a using Atom.induction_atom with
  | @h k R x =>
    cases k with
    | zero =>
      rw [Subsingleton.elim x (Fin.elim0 ∘ Fin.elim0), Bool.eq_iff_iff]
      simpa only [AtomicIdx.holds_rel, toStructure_relMap] using h0 (.rel R Fin.elim0)
    | succ k => exact isEmptyElim (x 0)

/-- On an empty carrier, every back-and-forth level coincides with isomorphism. -/
theorem isoSetoid_iff_bfEquivSetoid_of_isEmpty [IsEmpty V] {α : Ordinal.{o}}
    {c d : RelationalConfiguration L V} :
    isoSetoid L V c d ↔ bfEquivSetoid L V α c d :=
  ⟨fun h => isoSetoid_le_bfEquivSetoid α h,
    fun h => eq_of_bfEquivSetoid_zero (bfEquivSetoid_anti bot_le h) ▸ (isoSetoid L V).refl _⟩

/-- On a countable carrier, two configurations are isomorphic exactly when they are equivalent at
every back-and-forth level. This is Scott's back-and-forth argument for the decoded
structures. -/
theorem isoSetoid_iff_forall_bfEquivSetoid [Countable V] {c d : RelationalConfiguration L V} :
    isoSetoid L V c d ↔ ∀ α : Ordinal.{w}, bfEquivSetoid L V α c d := by
  rw [isoSetoid_apply]
  exact (@countable_potentialIso_iff_iso L V V c.toStructure d.toStructure _ _).symm.trans
    (@potentialIso_iff_bfEquiv_all L _ V V c.toStructure d.toStructure)

/-- Below `ω₁`, on a countable carrier and in a vocabulary with countably many relation symbols of
each arity, each back-and-forth level has Borel graph. -/
theorem measurableSet_setOf_bfEquivSetoid [Countable V] [∀ n, Countable (L.Relations n)]
    {α : Ordinal.{o}} (hα : α < Ordinal.omega 1) :
    MeasurableSet {p : RelationalConfiguration L V × RelationalConfiguration L V |
      bfEquivSetoid L V α p.1 p.2} :=
  measurableSet_setOf_bfEquiv hα Fin.elim0 Fin.elim0

/-- **The limit of a back-and-forth chain of configurations.** If `α` is monotone and
`bfEquivSetoid (α i + ω)` relates `c i` and `c (i + 1)` for every `i`, then some configuration on
`ℕ` is related to every `c i` by `bfEquivSetoid (α i)`. -/
theorem exists_limit_of_bfEquiv_chain {c : ℕ → RelationalConfiguration L ℕ}
    {α : ℕ → Ordinal.{o}} (hα : Monotone α)
    (h : ∀ i, bfEquivSetoid L ℕ (α i + Ordinal.omega0) (c i) (c (i + 1))) :
    ∃ d, ∀ i, bfEquivSetoid L ℕ (α i) d (c i) := by
  obtain ⟨S, hS⟩ := exists_structure_bfEquiv_of_bfEquiv_chain (M := fun _ => ℕ)
    (hM := fun i => (c i).toStructure) hα fun i => bfEquivSetoid_apply.mp (h i)
  refine ⟨@ofStructure L ℕ S, fun i => bfEquivSetoid_apply.mpr ?_⟩
  rw [toStructure_ofStructure]
  exact hS i

end TauCeti.RelationalConfiguration
