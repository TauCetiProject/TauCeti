/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.ScottHeight
public import TauCeti.ModelTheory.RelationalConfiguration.Separation
import TauCeti.GroupTheory.Perm.Basic

/-!
# Borel isomorphism on classes of relational configurations

For the positive results, let `L` be a relational language with countably many relation symbols
of each arity and `V` a countable carrier, so that the configurations on `V` form a Polish space;
the last part of this file shows that the countability of the language cannot be dropped. For a
set `K` of configurations, isomorphism restricted to `K` is the set of pairs
`{p | isoSetoid L V p.1 p.2} ∩ K ×ˢ K`, or the set of pairs of `K × K` related by
`(isoSetoid L V).comap Subtype.val`, measurable for the induced structure. This file says when it
is Borel.

* **Bounded Scott height.** If every configuration in `K` decodes to a structure of Scott height
  at most `β`, then isomorphism on `K` is back-and-forth equivalence at level `β`, because
  equivalence at the Scott height decides isomorphism
  (`TauCeti.RelationalConfiguration.comap_isoSetoid_eq_bfEquivSetoid_of_scottHeight_le`, in
  `TauCeti.ModelTheory.RelationalConfiguration.ScottHeight`). For `β < ω₁` it is therefore Borel on
  `K × K`, with no measurability of `K` needed, and Borel in the ambient square when `K` is. The
  same holds when the internal stabilization ordinals on `K` are bounded below `ω₁`,
  since the Scott height lies within `ω` of the internal stabilization ordinal.
* **One countable level.** Conversely, for analytic `K`, if isomorphism on `K` is Borel then it is
  back-and-forth equivalence at a single countable level. The pairs of `K` that are not isomorphic
  then form an analytic set, which uniform back-and-forth separation splits at one level. For Borel
  `K` this characterises Borel isomorphism on `K`.
* **Borel strata.** For `β < ω₁`, the configurations whose decoded structure stabilizes internally
  at `β`, and hence those whose internal stabilization ordinal is at most `β`, form a Borel set:
  internal stabilization is a countable conjunction of conditions on back-and-forth equivalence
  of tuples. The Scott height quantifies over all countable structures, and Borelness of its
  strata is not claimed here.
* **Countably many relation symbols are needed.** A measurable set of configurations depends on
  countably many atoms, so it cannot tell a configuration from those that agree with it except on
  one relation symbol it does not see. Making that symbol true everywhere or false everywhere gives
  two non-isomorphic configurations, so with uncountably many relation symbols, on a nonempty
  carrier, no isomorphism class is Borel and isomorphism itself is not Borel. On a countable
  nonempty carrier an isomorphism class is therefore Borel exactly when there are countably many
  relation symbols of each arity. The module
  `TauCeti.Examples.ModelTheory.RelationalConfiguration.BorelIsomorphism` applies this to a
  language of uncountably many unary predicates, where isomorphism on a countable carrier is
  back-and-forth equivalence at level `ω`, because every Scott height is at most `ω`, and yet it is
  not Borel: the characterisation by one countable level fails without countability. The strata
  need the countability too: with uncountably many binary relation symbols, on a carrier with two
  distinct elements, the configurations whose decoded structure stabilizes internally at `0` do not
  form a Borel set. Adding one edge of an unmentioned symbol to the empty configuration destroys
  stabilization at `0`.

## Main results

* `TauCeti.RelationalConfiguration.measurableSet_setOf_comap_isoSetoid_of_scottHeight_le`:
  isomorphism on any set of configurations whose Scott heights are at most `β < ω₁` is Borel for
  the induced measurable structure. The variants ending in `_of_selfStabilizationOrdinal_le` and
  `_of_internalScottRank_le` bound the internal stabilization ordinals or internal Scott ranks.
* `TauCeti.RelationalConfiguration.measurableSet_setOf_isoSetoid_left`: with countably many
  relation symbols of each arity and a countable carrier, every isomorphism class of configurations
  is Borel.
* `TauCeti.RelationalConfiguration.measurableSet_iso_inter_of_scottHeight_le` and
  `TauCeti.RelationalConfiguration.measurableSet_iso_inter_of_selfStabilizationOrdinal_le`: the
  same in the ambient square, for a Borel class.
* `TauCeti.RelationalConfiguration.measurableSet_iso_inter_iff_exists_bfLevel`: isomorphism on a
  Borel class is Borel exactly when it is back-and-forth equivalence at one countable level.
* `TauCeti.RelationalConfiguration.measurableSet_setOf_selfStabilizesCompletely` and
  `TauCeti.RelationalConfiguration.measurableSet_setOf_selfStabilizationOrdinal_le`: the strata
  of the internal stabilization ordinal below `ω₁` are Borel.
* `TauCeti.RelationalConfiguration.not_measurableSet_setOf_isoSetoid_left` and
  `TauCeti.RelationalConfiguration.not_measurableSet_setOf_isoSetoid`: with uncountably many
  relation symbols, on a nonempty carrier, neither the isomorphism classes nor isomorphism are
  Borel.
* `TauCeti.RelationalConfiguration.measurableSet_setOf_isoSetoid_left_iff`: on a countable
  nonempty carrier, an isomorphism class is Borel exactly when every `L.Relations n` is countable.
* `TauCeti.RelationalConfiguration.not_measurableSet_setOf_selfStabilizesCompletely_zero` and
  `TauCeti.RelationalConfiguration.not_measurableSet_setOf_selfStabilizationOrdinal_le_zero`: with
  uncountably many binary relation symbols, on a carrier with two distinct elements, the stratum at
  `0` is not Borel.

## References

* David Marker, *Lectures on Infinitary Model Theory*, lecture notes, University of Illinois at
  Chicago, 2013, Theorem 11.19: isomorphism on the models of a sentence of a countable vocabulary
  is Borel exactly when their Scott ranks are bounded below `ω₁`. Here the bound may be on the
  Scott height or on the internal ordinals: for countable structures these lie within `ω` of each
  other, so either bound below `ω₁` gives the other. For the converse, this file proves that Borel
  isomorphism is back-and-forth equivalence at one countable level, rather than a bound on the
  ranks.
* Cameron Freer's `cameronfreer/infinitary-logic`, checkpoint
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b` (Apache-2.0), covers related material in
  `InfinitaryLogic/Descriptive/IsomorphismBorel.lean`. The proofs here are built directly on
  Tau Ceti's Scott height, `bfEquivSetoid` and uniform back-and-forth separation.
-/

public section

universe u v w o

open FirstOrder FirstOrder.Language MeasureTheory Set Function
open scoped Ordinal

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

/-! ### Isomorphism on classes of bounded Scott height -/

/-- In a vocabulary with countably many relation symbols of each arity, on a countable carrier, a
countable uniform bound on the Scott heights of the decoded structures makes isomorphism Borel on
`K`, for the induced measurable structure. No measurability of `K` is required. -/
theorem measurableSet_setOf_comap_isoSetoid_of_scottHeight_le [Countable V]
    [∀ n, Countable (L.Relations n)] {K : Set (RelationalConfiguration L V)} {β : Ordinal.{w}}
    (hβ : β < ω₁) (hK : ∀ c ∈ K, @scottHeight L _ V c.toStructure ≤ β) :
    MeasurableSet {p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2} := by
  rw [comap_isoSetoid_eq_bfEquivSetoid_of_scottHeight_le hK]
  exact (measurableSet_setOf_bfEquivSetoid hβ).preimage
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd))

/-- **Isomorphism classes are Borel.** In a vocabulary with countably many relation symbols of
each arity, on a countable carrier, the configurations isomorphic to `c` form a Borel set: the
class of `c` for back-and-forth equivalence at the Scott height of `c`, a countable level. -/
theorem measurableSet_setOf_isoSetoid_left [Countable V] [∀ n, Countable (L.Relations n)]
    (c : RelationalConfiguration L V) : MeasurableSet {d | isoSetoid L V c d} := by
  have h : {d | isoSetoid L V c d} =
      {d | bfEquivSetoid L V (@scottHeight L _ V c.toStructure) c d} := by
    ext d
    exact isoSetoid_iff_bfEquivSetoid_of_scottHeight_le le_rfl
  rw [h]
  exact (measurableSet_setOf_bfEquivSetoid
    (@scottHeight_lt_omega_one L _ V c.toStructure _)).preimage measurable_prodMk_left

/-- A bound `β < ω₁` on the internal stabilization ordinals on `K` gives the bound `β + ω < ω₁` on
the Scott heights on `K`. -/
private theorem scottHeight_le_add_omega0_of_selfStabilizationOrdinal_le
    {K : Set (RelationalConfiguration L V)} {β : Ordinal.{w}} (hβ : β < ω₁)
    (hK : ∀ c ∈ K, @selfStabilizationOrdinal L _ V c.toStructure ≤ β) :
    β + ω < ω₁ ∧ ∀ c ∈ K, @scottHeight L _ V c.toStructure ≤ β + ω :=
  ⟨Ordinal.isPrincipal_add_omega 1 hβ Ordinal.omega0_lt_omega_one, fun c hc =>
    (@scottHeight_le_selfStabilizationOrdinal_add_omega0 L _ V c.toStructure).trans
      (add_le_add_left (hK c hc) ω)⟩

/-- In a vocabulary with countably many relation symbols of each arity, on a countable carrier, a
countable bound on the internal stabilization ordinals of the decoded structures makes
isomorphism Borel on `K`, for the induced measurable structure. The associated bound on Scott
height is `β + ω`. -/
theorem measurableSet_setOf_comap_isoSetoid_of_selfStabilizationOrdinal_le [Countable V]
    [∀ n, Countable (L.Relations n)] {K : Set (RelationalConfiguration L V)} {β : Ordinal.{w}}
    (hβ : β < ω₁) (hK : ∀ c ∈ K, @selfStabilizationOrdinal L _ V c.toStructure ≤ β) :
    MeasurableSet {p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2} := by
  obtain ⟨hβω, hKβω⟩ := scottHeight_le_add_omega0_of_selfStabilizationOrdinal_le hβ hK
  exact measurableSet_setOf_comap_isoSetoid_of_scottHeight_le hβω hKβω

/-- In a vocabulary with countably many relation symbols of each arity, on a countable carrier, a
countable bound on the internal Scott ranks of the decoded structures makes isomorphism Borel on
`K`, for the induced measurable structure. -/
theorem measurableSet_setOf_comap_isoSetoid_of_internalScottRank_le [Countable V]
    [∀ n, Countable (L.Relations n)] {K : Set (RelationalConfiguration L V)} {β : Ordinal.{w}}
    (hβ : β < ω₁) (hK : ∀ c ∈ K, @internalScottRank L _ V c.toStructure ≤ β) :
    MeasurableSet {p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2} :=
  measurableSet_setOf_comap_isoSetoid_of_selfStabilizationOrdinal_le hβ fun c hc =>
    (@selfStabilizationOrdinal_le_internalScottRank L _ V c.toStructure).trans (hK c hc)

/-! ### Borel isomorphism is decided at one countable level -/

/-- If `K` is an analytic set of configurations on which isomorphism is Borel, then isomorphism on
`K` is back-and-forth equivalence at a single countable level. -/
theorem exists_bfLevel_of_measurableSet_iso_inter [Countable V] [∀ n, Countable (L.Relations n)]
    {K : Set (RelationalConfiguration L V)} (hK : AnalyticSet K)
    (h : MeasurableSet
      ({p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} ∩
        K ×ˢ K)) :
    ∃ β : Ordinal.{o}, β < ω₁ ∧
      {p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} ∩
          K ×ˢ K =
        {p | bfEquivSetoid L V β p.1 p.2} ∩ K ×ˢ K := by
  -- The non-isomorphic pairs of `K` form an analytic set, separated at one countable level.
  obtain ⟨β, hβ, hsep⟩ := exists_uniform_bfSeparation.{u, v, w, o}
    ((hK.prod hK).inter_measurableSet h.compl) fun p hp hiso => hp.2 ⟨hiso, hp.1⟩
  refine ⟨β, hβ, Subset.antisymm (fun p hp => ⟨isoSetoid_le_bfEquivSetoid β hp.1, hp.2⟩)
    fun p hp => ⟨?_, hp.2⟩⟩
  by_contra hiso
  exact hsep p ⟨hp.2, fun h' => hiso h'.1⟩ hp.1

/-- **Borel isomorphism is decided at one countable level.** In a vocabulary with countably many
relation symbols of each arity, on a countable carrier, isomorphism restricted to a Borel set `K`
of configurations is Borel exactly when it is back-and-forth equivalence on `K` at some level
`β < ω₁`. -/
theorem measurableSet_iso_inter_iff_exists_bfLevel [Countable V]
    [∀ n, Countable (L.Relations n)] {K : Set (RelationalConfiguration L V)}
    (hK : MeasurableSet K) :
    MeasurableSet
        ({p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} ∩
          K ×ˢ K) ↔
      ∃ β : Ordinal.{o}, β < ω₁ ∧
        {p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} ∩
            K ×ˢ K =
          {p | bfEquivSetoid L V β p.1 p.2} ∩ K ×ˢ K := by
  refine ⟨exists_bfLevel_of_measurableSet_iso_inter hK.analyticSet, fun ⟨β, hβ, heq⟩ => ?_⟩
  rw [heq]
  exact (measurableSet_setOf_bfEquivSetoid hβ).inter (hK.prod hK)

/-! ### Isomorphism on Borel classes of bounded Scott height -/

/-- **Borel isomorphism under bounded Scott height.** In a vocabulary with countably many relation
symbols of each arity, on a countable carrier, isomorphism restricted to a Borel set `K` of
configurations whose decoded structures have Scott height at most `β < ω₁` is Borel. -/
theorem measurableSet_iso_inter_of_scottHeight_le [Countable V] [∀ n, Countable (L.Relations n)]
    {K : Set (RelationalConfiguration L V)} (hK : MeasurableSet K) {β : Ordinal.{w}}
    (hβ : β < ω₁) (hKβ : ∀ c ∈ K, @scottHeight L _ V c.toStructure ≤ β) :
    MeasurableSet
      ({p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} ∩
        K ×ˢ K) :=
  (measurableSet_iso_inter_iff_exists_bfLevel hK).2
    ⟨β, hβ, iso_inter_eq_bfEquivSetoid_inter_of_scottHeight_le hKβ⟩

/-- **Borel isomorphism under bounded internal stabilization.** In a vocabulary with countably many
relation symbols of each arity, on a countable carrier, isomorphism restricted to a Borel set `K`
of configurations whose decoded structures have internal stabilization ordinal at most `β < ω₁`
is Borel. -/
theorem measurableSet_iso_inter_of_selfStabilizationOrdinal_le [Countable V]
    [∀ n, Countable (L.Relations n)] {K : Set (RelationalConfiguration L V)}
    (hK : MeasurableSet K) {β : Ordinal.{w}} (hβ : β < ω₁)
    (hKβ : ∀ c ∈ K, @selfStabilizationOrdinal L _ V c.toStructure ≤ β) :
    MeasurableSet
      ({p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} ∩
        K ×ˢ K) := by
  obtain ⟨hβω, hKβω⟩ := scottHeight_le_add_omega0_of_selfStabilizationOrdinal_le hβ hKβ
  exact measurableSet_iso_inter_of_scottHeight_le hK hβω hKβω

/-! ### Borel strata of the internal stabilization ordinal -/

/-- In a vocabulary with countably many relation symbols of each arity, on a countable carrier,
the configurations whose decoded structure stabilizes internally at a level `β < ω₁` form a Borel
set. -/
theorem measurableSet_setOf_selfStabilizesCompletely [Countable V]
    [∀ n, Countable (L.Relations n)] {β : Ordinal.{o}} (hβ : β < ω₁) :
    MeasurableSet
      {c : RelationalConfiguration L V | @SelfStabilizesCompletely L _ V c.toStructure β} := by
  -- Pull back the Borel back-and-forth conditions along the diagonal `c ↦ (c, c)`.
  have hbf (γ : Ordinal.{o}) (hγ : γ < ω₁) (n : ℕ) (a b : Fin n → V) :
      Measurable fun c : RelationalConfiguration L V =>
        @BFEquiv L _ V V c.toStructure c.toStructure γ n a b :=
    measurableSet_setOfPred.1
      ((measurable_id.prodMk measurable_id) (measurableSet_setOf_bfEquiv hγ a b))
  have hβ' : β + 1 < ω₁ := (Cardinal.isSuccLimit_omega 1).add_one_lt hβ
  simp only [selfStabilizesCompletely_def]
  exact measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.forall fun a =>
    Measurable.forall fun b => (hbf β hβ n a b).iff (hbf (β + 1) hβ' n a b))

/-- **Borel strata of the internal stabilization ordinal.** In a vocabulary with countably many
relation symbols of each arity, on a countable carrier, the configurations whose decoded structure
has internal stabilization ordinal at most `β < ω₁` form a Borel set. -/
theorem measurableSet_setOf_selfStabilizationOrdinal_le [Countable V]
    [∀ n, Countable (L.Relations n)] {β : Ordinal.{w}} (hβ : β < ω₁) :
    MeasurableSet
      {c : RelationalConfiguration L V | @selfStabilizationOrdinal L _ V c.toStructure ≤ β} := by
  simp only [selfStabilizationOrdinal_le_iff]
  exact measurableSet_setOf_selfStabilizesCompletely hβ

/-! ### Uncountably many relation symbols -/

omit [L.IsRelational] in
/-- Countably many atoms mention countably many relation symbols: among uncountably many symbols
`f i`, some `f i` has no atom in a countable set `I`. -/
private theorem exists_forall_symbol_ne {ι : Type*} [Uncountable ι]
    {f : ι → Σ n, L.Relations n} (hf : Injective f) {I : Set (Atom L V)} (hI : I.Countable) :
    ∃ i, ∀ a ∈ I, a.symbol ≠ f i := by
  by_contra! h
  exact not_countable_univ (α := ι)
    (((hI.image Atom.symbol).preimage hf).mono fun i _ => (h i).imp fun _ ha => ⟨ha.1, ha.2⟩)

/-- **Isomorphism classes need countably many relation symbols.** With uncountably many relation
symbols, on a nonempty carrier, no isomorphism class of configurations is Borel. -/
theorem not_measurableSet_setOf_isoSetoid_left [Nonempty V] [Uncountable (Σ n, L.Relations n)]
    (c : RelationalConfiguration L V) : ¬ MeasurableSet {d | isoSetoid L V c d} := by
  classical
  intro hS
  obtain ⟨I, hI, hS⟩ := exists_countable_mem_iff_of_measurableSet hS
  obtain ⟨⟨n, R⟩, hR⟩ := exists_forall_symbol_ne injective_id hI
  simp only [id] at hR
  -- `e b` gives every atom of `R` the value `b` and agrees with `c` elsewhere, in particular on
  -- `I`; so both `e true` and `e false` would be isomorphic to `c`, but they disagree on `R`
  let e (b : Bool) : RelationalConfiguration L V :=
    mk fun a => if a.symbol = ⟨n, R⟩ then b else c.eval a
  have he (b : Bool) : isoSetoid L V c (e b) :=
    (hS fun a ha => by simp [e, hR a ha]).1 ((isoSetoid L V).refl' c)
  obtain ⟨f⟩ := isoSetoid_apply.1 <|
    (isoSetoid L V).trans' ((isoSetoid L V).symm' (he true)) (he false)
  have := @Language.Equiv.map_rel L V V (e true).toStructure (e false).toStructure f n R
    fun _ => Classical.arbitrary V
  simp [e] at this

/-- **Borel isomorphism classes characterise countable languages.** On a countable nonempty
carrier, an isomorphism class of configurations is Borel exactly when there are countably many
relation symbols of each arity. -/
theorem measurableSet_setOf_isoSetoid_left_iff [Countable V] [Nonempty V]
    (c : RelationalConfiguration L V) :
    MeasurableSet {d | isoSetoid L V c d} ↔ ∀ n, Countable (L.Relations n) := by
  refine ⟨fun h => ?_, fun _ => measurableSet_setOf_isoSetoid_left c⟩
  by_contra! hn
  obtain ⟨n, hn⟩ := hn
  have : Uncountable (Σ n, L.Relations n) := (sigma_mk_injective (i := n)).uncountable
  exact not_measurableSet_setOf_isoSetoid_left c h

/-- **Isomorphism needs countably many relation symbols.** With uncountably many relation symbols,
on a nonempty carrier, isomorphism of configurations is not Borel. -/
theorem not_measurableSet_setOf_isoSetoid [Nonempty V] [Uncountable (Σ n, L.Relations n)] :
    ¬ MeasurableSet
      {p : RelationalConfiguration L V × RelationalConfiguration L V | isoSetoid L V p.1 p.2} :=
  fun h => not_measurableSet_setOf_isoSetoid_left (mk fun _ => false)
    (h.preimage measurable_prodMk_left)

/-- In the configuration with no true atom every permutation is an automorphism, so tuples of the
same atomic type are equivalent at every level. -/
private theorem selfStabilizesCompletely_zero_mk_false :
    @SelfStabilizesCompletely L _ V (mk fun _ => false).toStructure (0 : Ordinal.{o}) := by
  let := (mk fun _ : Atom L V => false).toStructure
  refine (selfStabilizesCompletely_def V 0).2 fun n a b =>
    ⟨fun hab => ?_, fun hab => hab.mono le_self_add⟩
  obtain ⟨σ, -, hσ⟩ := exists_perm_apply_eq_of_eq_iff (fun _ : V => ())
    (BFEquiv.zero.1 hab).eq_iff fun _ => rfl
  let e : V ≃[L] V :=
    { toEquiv := σ, map_fun' := fun f => isEmptyElim f, map_rel' := fun R x => by simp }
  have hb : ⇑e ∘ a = b := funext hσ
  exact hb ▸ e.bfEquiv _ a

/-- A configuration whose only true atom is an edge `R(v, w)` with `v ≠ w` does not stabilize
internally at `0`: the vertices `v` and `w` have the same atomic type, but only `v` has an
outgoing edge. -/
private theorem not_selfStabilizesCompletely_zero {c : RelationalConfiguration L V}
    {R : L.Relations 2} {v w : V} (hvw : v ≠ w)
    (hc : ∀ a, c.eval a = true ↔ a = atom R ![v, w]) :
    ¬ @SelfStabilizesCompletely L _ V c.toStructure (0 : Ordinal.{o}) := by
  let := c.toStructure
  intro h
  have h0 : BFEquiv (L := L) (0 : Ordinal.{o}) 1 ![v] ![w] := by
    refine BFEquiv.zero.2 ((sameAtomicType_iff _ _).2
      ⟨fun i j => by simp [Subsingleton.elim i j], fun r f => ?_⟩)
    simp only [toStructure_relMap, hc, atom_eq_atom_iff, Sigma.mk.injEq]
    -- neither `![v] ∘ f` nor `![w] ∘ f` is the non-constant pair `![v, w]`
    refine iff_of_false ?_ ?_ <;> rintro ⟨⟨rfl, -⟩, hf⟩
    · exact hvw (by simpa using congrFun (eq_of_heq hf) 1)
    · exact hvw (by simpa using (congrFun (eq_of_heq hf) 0).symm)
  have h1 : BFEquiv (L := L) (1 : Ordinal.{o}) 1 ![v] ![w] := by
    simpa using ((selfStabilizesCompletely_def V 0).1 h 1 ![v] ![w]).1 h0
  -- the edge `R(v, w)` has no counterpart `R(w, y)`
  obtain ⟨y, hy⟩ := ((BFEquiv.one _ _).1 h1).2.1 w
  have h2 : w = v ∧ y = w := by simpa [hc] using hy.rel_iff R id
  exact hvw h2.1.symm

/-- **The strata need countably many relation symbols.** With uncountably many binary relation
symbols, on a carrier with two distinct elements, the configurations whose decoded structure
stabilizes internally at `0` do not form a Borel set. -/
theorem not_measurableSet_setOf_selfStabilizesCompletely_zero [Nontrivial V]
    [Uncountable (L.Relations 2)] :
    ¬ MeasurableSet
      {c : RelationalConfiguration L V | @SelfStabilizesCompletely L _ V c.toStructure
        (0 : Ordinal.{o})} := by
  classical
  intro hS
  obtain ⟨I, hI, hS⟩ := exists_countable_mem_iff_of_measurableSet hS
  obtain ⟨R, hR⟩ := exists_forall_symbol_ne (sigma_mk_injective (i := 2)) hI
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  -- adding the edge `R(v, w)`, which lies outside `I`, destroys stabilization at `0`
  refine not_selfStabilizesCompletely_zero (c := mk fun a => decide (a = atom R ![v, w]))
    (R := R) hvw (fun a => by simp) ((hS fun a ha => ?_).1 selfStabilizesCompletely_zero_mk_false)
  have : a ≠ atom R ![v, w] := fun h => hR a ha (by rw [h, Atom.symbol_atom])
  simp [this]

/-- With uncountably many binary relation symbols, on a carrier with two distinct elements, the
configurations whose decoded structure has internal stabilization ordinal `0` do not form a Borel
set. -/
theorem not_measurableSet_setOf_selfStabilizationOrdinal_le_zero [Nontrivial V]
    [Uncountable (L.Relations 2)] :
    ¬ MeasurableSet
      {c : RelationalConfiguration L V | @selfStabilizationOrdinal L _ V c.toStructure ≤ 0} := by
  simp only [selfStabilizationOrdinal_le_iff]
  exact not_measurableSet_setOf_selfStabilizesCompletely_zero

end TauCeti.RelationalConfiguration
