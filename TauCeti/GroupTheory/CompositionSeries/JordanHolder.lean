/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Order.JordanHolder
public import TauCeti.Algebra.Category.Grp.FiniteGrp
public import TauCeti.GroupTheory.CompositionSeries.Diamond
import TauCeti.Data.Fintype.Fin

/-!
# The Jordan–Hölder theorem for composition series of groups

Any two composition series of a group have the same successive quotients, up to isomorphism and
counted with multiplicity. This is Mathlib's `CompositionSeries.jordan_holder` for the
Jordan–Hölder lattice structure `Subgroup.isCompositionStepJordanHolderLattice` on `Subgroup G`,
whose maximality relation is `Subgroup.IsCompositionStep`, combined with Noether's second
isomorphism theorem, which realizes the elementary isomorphisms of intervals
`[x, x ⊔ y] ≅ [x ⊓ y, y]` of that structure as group isomorphisms
`(x ⊔ y) ⧸ x ≃* y ⧸ (x ⊓ y)`.

For a finite group `G`, `TauCeti.GroupCompositionSeries.factors s` is the multiset of the
isomorphism classes, in `TauCeti.IsoClass`, of the simple successive quotients of a composition
series `s`. By Jordan–Hölder it is the same for every composition series: these are the
composition factors `TauCeti.compositionFactors G`, and their number is the composition length
`TauCeti.compositionLength G`. A composition series of a normal subgroup `N`, pushed into `G`,
followed by the preimages of the terms of a composition series of `G ⧸ N`, is a composition
series of `G`; hence the composition factors of `G` are those of `N` together with those of
`G ⧸ N`, and composition length is additive.

## Main definitions

* `Subgroup.isCompositionStepJordanHolderLattice`: the Jordan–Hölder lattice structure on
  `Subgroup G` given by composition steps.
* `TauCeti.GroupCompositionSeries.extension`: a composition series of a normal subgroup `N`,
  pushed into `G`, followed by the preimages of a composition series of `G ⧸ N`.
* `TauCeti.GroupCompositionSeries.factors`: the multiset of factors of a composition series of a
  finite group.
* `TauCeti.compositionFactors G`, `TauCeti.compositionLength G`: the composition factors and the
  composition length of a finite group.

## Main results

* `TauCeti.GroupCompositionSeries.jordan_holder`: **Jordan–Hölder** for an arbitrary group: two
  composition series have the same length, and their factors correspond bijectively up to
  isomorphism.
* `TauCeti.GroupCompositionSeries.factors_eq`: two composition series of a finite group have the
  same multiset of factors.
* `TauCeti.GroupCompositionSeries.factors_extension`: the factors of the extension are those of
  the two series.
* `TauCeti.GroupCompositionSeries.factors_add`: the factors of composition series of `G ⧸ N` and
  of `N` add up to the factors of a composition series of `G`.
* `TauCeti.compositionLength_quotient_add`: `ℓ(G ⧸ N) + ℓ(N) = ℓ(G)`.
* `TauCeti.compositionFactors_quotient_subgroupOf_add`: the same additivity for a subgroup `A`
  normal in a larger subgroup `B`.
* `TauCeti.compositionFactors_quotient_le_of_le`: the composition factors of `G ⧸ M` occur among
  those of `G ⧸ N` for `N ≤ M`.
* `TauCeti.compositionFactors_congr`, `TauCeti.compositionLength_congr`: composition factors and
  composition length are isomorphism invariants.
* `TauCeti.compositionLength_eq_zero_iff`, `TauCeti.compositionLength_eq_one_iff`: a finite group
  has composition length `0` exactly when it is trivial, and `1` exactly when it is simple.

## References

* [J. S. Milne, *Group Theory*, version 4.01][milne2025gt], Theorem 6.2.
-/

public section

open QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G]

/-- The Jordan–Hölder lattice structure on `Subgroup G` in which `H` is maximal in `K` when `H`
gives a composition step to `K`, that is, when `H` is a maximal normal subgroup of `K`.

This is not an instance: for a commutative group `G`, `Subgroup G` is a modular lattice, and
Mathlib's instance for modular lattices already gives a Jordan–Hölder lattice structure, by the
covering relation. -/
abbrev isCompositionStepJordanHolderLattice : JordanHolderLattice (Subgroup G) where
  IsMaximal := IsCompositionStep
  lt_of_isMaximal h := h.lt
  sup_eq_of_isMaximal := sup_eq_of_isCompositionStep_of_ne
  isMaximal_inf_left_of_isMaximal_sup _ h := isCompositionStep_inf_of_isCompositionStep_sup _ _ h

/-- Two pairs of subgroups are equal, or are both normal inclusions with isomorphic quotients.
Unlike isomorphism of quotients alone, this is an equivalence relation on all pairs. -/
private def QuotientRel (p q : Subgroup G × Subgroup G) : Prop :=
  p = q ∨ ∃ (_ : (p.1.subgroupOf p.2).Normal) (_ : (q.1.subgroupOf q.2).Normal),
    Nonempty ((p.2 ⧸ p.1.subgroupOf p.2) ≃* (q.2 ⧸ q.1.subgroupOf q.2))

/-- Isomorphic intervals for the Jordan–Hölder lattice structure of composition steps are equal or
have isomorphic quotients: the generating isomorphisms `[x, x ⊔ y] ≅ [x ⊓ y, y]` are Noether's
second isomorphism theorem. -/
private theorem quotientRel_of_iso {p q : Subgroup G × Subgroup G}
    (h : @JordanHolderLattice.Iso _ _ isCompositionStepJordanHolderLattice p q) :
    QuotientRel p q := by
  let := isCompositionStepJordanHolderLattice (G := G)
  refine JordanHolderLattice.Iso.rel QuotientRel (Or.inl rfl) ?_ ?_ ?_ h
  · rintro p q (rfl | ⟨_, _, ⟨e⟩⟩)
    exacts [Or.inl rfl, Or.inr ⟨_, _, ⟨e.symm⟩⟩]
  · rintro p q r (rfl | ⟨_, _, ⟨e⟩⟩) (rfl | ⟨_, _, ⟨e'⟩⟩)
    exacts [Or.inl rfl, Or.inr ⟨_, _, ⟨e'⟩⟩, Or.inr ⟨_, _, ⟨e⟩⟩, Or.inr ⟨_, _, ⟨e.trans e'⟩⟩]
  -- `IsMaximal` is `IsCompositionStep` by definition of `isCompositionStepJordanHolderLattice`.
  · intro x y (h : x.IsCompositionStep (x ⊔ y))
    rw [sup_comm x y] at h ⊢
    rw [inf_comm x y]
    have hle : y ≤ normalizer x :=
      le_sup_left.trans ((normal_subgroupOf_iff_le_normalizer le_sup_right).1 h.normal)
    have := h.normal
    have := (isCompositionStep_inf_of_isCompositionStep_sup y x h).normal
    have := normal_subgroupOf_of_le_normalizer hle
    exact Or.inr ⟨_, _, ⟨((quotientMulEquivOfEq (inf_subgroupOf_left x y)).trans
      (quotientInfEquivProdNormalizerQuotient y x hle)).symm⟩⟩

end Subgroup

namespace TauCeti

variable {G : Type*} [Group G]

namespace GroupCompositionSeries

/-- **The Jordan–Hölder theorem** for composition series of a group: two composition series of `G`
have the same length, and there is a bijection between their steps matching each factor of the
first series with an isomorphic factor of the second. -/
theorem jordan_holder (s t : GroupCompositionSeries G) :
    ∃ e : Fin s.length ≃ Fin t.length, ∀ i,
      Nonempty ((s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) ≃*
        (t (e i).succ ⧸ (t (e i).castSucc).subgroupOf (t (e i).succ))) := by
  let := Subgroup.isCompositionStepJordanHolderLattice (G := G)
  -- Under this structure, `CompositionSeries (Subgroup G)` is a series of composition steps, and
  -- `ofLE` reinterprets `s` and `t` as such with the same terms.
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder (s.toRelSeries.ofLE fun _ h ↦ h)
    (t.toRelSeries.ofLE fun _ h ↦ h) (s.head_eq_bot.trans t.head_eq_bot.symm)
    (s.last_eq_top.trans t.last_eq_top.symm)
  refine ⟨e, fun i ↦ ?_⟩
  rcases Subgroup.quotientRel_of_iso (he i) with h | ⟨_, _, h⟩
  · exact ⟨QuotientGroup.equivQuotientSubgroupOfOfEq (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2⟩
  · exact h

/-- Two composition series of a group have the same length. -/
theorem length_eq (s t : GroupCompositionSeries G) : s.length = t.length := by
  obtain ⟨e, -⟩ := s.jordan_holder t
  simpa using Fintype.card_congr e

/-- The only step of a composition series of length one goes from `⊥` to `⊤`. -/
private theorem eq_bot_and_eq_top_of_length_eq_one
    (s : GroupCompositionSeries G) (h : s.length = 1) (i : Fin s.length) :
    s i.castSucc = ⊥ ∧ s i.succ = ⊤ := by
  have hi : i.val = 0 := by omega
  rw [show i.castSucc = 0 from Fin.ext (by simp [hi]), s.apply_zero,
    show i.succ = Fin.last s.length from Fin.ext (by simp [hi, h])]
  exact ⟨rfl, s.apply_last⟩

variable [Finite G]

/-- The **factors** of a composition series `s` of a finite group: the multiset of the isomorphism
classes of its simple successive quotients `s (i + 1) ⧸ s i`. -/
noncomputable def factors (s : GroupCompositionSeries G) : Multiset IsoClass :=
  Finset.univ.val.map fun i : Fin s.length ↦
    IsoClass.mk (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))

/-- The factors of a composition series, indexed by its steps. -/
theorem factors_def (s : GroupCompositionSeries G) :
    s.factors = Finset.univ.val.map fun i : Fin s.length ↦
      IsoClass.mk (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) :=
  (rfl)

/-- The factors of a composition series are the classes of its successive quotients. -/
theorem mem_factors {s : GroupCompositionSeries G} {c : IsoClass} :
    c ∈ s.factors ↔ ∃ i : Fin s.length,
      IsoClass.mk (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) = c := by
  simp [factors_def]

/-- A composition series has as many factors as its length. -/
@[simp]
theorem card_factors (s : GroupCompositionSeries G) : Multiset.card s.factors = s.length := by
  simp [factors_def]

/-- **Jordan–Hölder for composition series**: two composition series of a finite group have the
same multiset of factors. -/
theorem factors_eq (s t : GroupCompositionSeries G) : s.factors = t.factors := by
  obtain ⟨e, he⟩ := s.jordan_holder t
  rw [factors_def, factors_def, ← Finset.univ_map_equiv_to_embedding e, Finset.map_val,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ IsoClass.mk_eq_mk_of_mulEquiv (he i).some

/-- Equal normal inclusions have the same factor class. The normality hypotheses are implicit
arguments, so that they are found by unification where instance search does not apply. -/
private theorem mk_quotient_congr {H K H' K' : Subgroup G} {_ : (H.subgroupOf K).Normal}
    {_ : (H'.subgroupOf K').Normal} (hH : H = H') (hK : K = K') :
    IsoClass.mk (K ⧸ H.subgroupOf K) = IsoClass.mk (K' ⧸ H'.subgroupOf K') :=
  IsoClass.mk_eq_mk_of_mulEquiv (QuotientGroup.equivQuotientSubgroupOfOfEq hH hK)

end GroupCompositionSeries

section Extension

variable {N : Subgroup G} [N.Normal]

namespace GroupCompositionSeries

/-- Pushing subgroups of `N` into `G` preserves composition steps. -/
def mapSubtypeHom (N : Subgroup G) :
    SetRel.Hom {p : Subgroup N × Subgroup N | p.1.IsCompositionStep p.2}
      {p : Subgroup G × Subgroup G | p.1.IsCompositionStep p.2} :=
  ⟨fun H ↦ H.map N.subtype, fun {_ _} h ↦ h.map_subtype⟩

/-- `mapSubtypeHom N` sends a subgroup of `N` to its image in `G`. -/
@[simp]
theorem mapSubtypeHom_apply (N : Subgroup G) (H : Subgroup N) :
    mapSubtypeHom N H = H.map N.subtype :=
  (rfl)

/-- Pulling subgroups back along a surjective homomorphism preserves composition steps. -/
def comapHom {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f) :
    SetRel.Hom {p : Subgroup Q × Subgroup Q | p.1.IsCompositionStep p.2}
      {p : Subgroup G × Subgroup G | p.1.IsCompositionStep p.2} :=
  ⟨fun H ↦ H.comap f, fun {_ _} h ↦ h.comap _ hf⟩

/-- `comapHom f hf` sends a subgroup to its preimage under `f`. -/
@[simp]
theorem comapHom_apply {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (H : Subgroup Q) : comapHom f hf H = H.comap f :=
  (rfl)

/-- Pulling subgroups of `G ⧸ N` back to `G` preserves composition steps. -/
def comapMkHom (N : Subgroup G) [N.Normal] :
    SetRel.Hom {p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) | p.1.IsCompositionStep p.2}
      {p : Subgroup G × Subgroup G | p.1.IsCompositionStep p.2} :=
  comapHom (mk' N) (mk'_surjective N)

/-- `comapMkHom N` sends a subgroup of `G ⧸ N` to its preimage in `G`. -/
@[simp]
theorem comapMkHom_apply (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    comapMkHom N H = H.comap (mk' N) :=
  (rfl)

/-- The pushed composition series of `N` ends where the pulled-back composition series of `G ⧸ N`
starts, at `N`. -/
theorem last_map_mapSubtypeHom_eq_head (t : GroupCompositionSeries N)
    (s : GroupCompositionSeries (G ⧸ N)) :
    (t.toRelSeries.map (mapSubtypeHom N)).last = (s.toRelSeries.map (comapMkHom N)).head := by
  simp [mapSubtypeHom, comapMkHom, t.last_eq_top, s.head_eq_bot, Subgroup.map_top,
    Subgroup.range_subtype]

/-- A composition series of a normal subgroup `N`, pushed into `G`, followed by the preimages of
the terms of a composition series of `G ⧸ N`: a composition series of `G` passing through `N`. -/
@[expose] def extension (t : GroupCompositionSeries N)
    (s : GroupCompositionSeries (G ⧸ N)) : GroupCompositionSeries G where
  toRelSeries := (t.toRelSeries.map (mapSubtypeHom N)).smash (s.toRelSeries.map (comapMkHom N))
    (last_map_mapSubtypeHom_eq_head t s)
  head_eq_bot := by simp [mapSubtypeHom, t.head_eq_bot]
  last_eq_top := by simp [comapMkHom, s.last_eq_top]

/-- The length of the extension is the sum of the lengths of the two series. -/
@[simp]
theorem length_extension (t : GroupCompositionSeries N) (s : GroupCompositionSeries (G ⧸ N)) :
    (t.extension s).length = t.length + s.length :=
  (rfl)

/-- The first `t.length` steps of the extension start at the terms of `t`, pushed into `G`. -/
theorem extension_castAdd (t : GroupCompositionSeries N) (s : GroupCompositionSeries (G ⧸ N))
    (i : Fin t.length) :
    t.extension s (i.castAdd s.length).castSucc = (t i.castSucc).map N.subtype :=
  RelSeries.smash_castAdd (last_map_mapSubtypeHom_eq_head t s) i

/-- The first `t.length` steps of the extension end at the terms of `t`, pushed into `G`. -/
theorem extension_succ_castAdd (t : GroupCompositionSeries N) (s : GroupCompositionSeries (G ⧸ N))
    (i : Fin t.length) :
    t.extension s (i.castAdd s.length).succ = (t i.succ).map N.subtype :=
  RelSeries.smash_succ_castAdd (last_map_mapSubtypeHom_eq_head t s) i

/-- The last `s.length` steps of the extension start at the preimages of the terms of `s`. -/
theorem extension_natAdd (t : GroupCompositionSeries N) (s : GroupCompositionSeries (G ⧸ N))
    (i : Fin s.length) :
    t.extension s (i.natAdd t.length).castSucc = (s i.castSucc).comap (mk' N) :=
  RelSeries.smash_natAdd (last_map_mapSubtypeHom_eq_head t s) i

/-- The last `s.length` steps of the extension end at the preimages of the terms of `s`. -/
theorem extension_succ_natAdd (t : GroupCompositionSeries N) (s : GroupCompositionSeries (G ⧸ N))
    (i : Fin s.length) :
    t.extension s (i.natAdd t.length).succ = (s i.succ).comap (mk' N) :=
  RelSeries.smash_succ_natAdd (last_map_mapSubtypeHom_eq_head t s) i

/-- The extension passes through `N`, as its term of index `t.length`. -/
theorem extension_mk_length (t : GroupCompositionSeries N) (s : GroupCompositionSeries (G ⧸ N)) :
    t.extension s ⟨t.length, by simp⟩ = N := by
  refine (RelSeries.smash_castLE (last_map_mapSubtypeHom_eq_head t s) (Fin.last _)).trans ?_
  -- The pushed series ends at the image of the last term of `t`, by definition of `RelSeries.map`.
  change t.toRelSeries.last.map N.subtype = N
  rw [t.last_eq_top, Subgroup.map_top, Subgroup.range_subtype]

/-- Pulling a step back along a surjective homomorphism does not change its factor class. -/
private theorem mk_comap_quotient {Q : Type*} [Group Q] [Finite Q] (f : G →* Q)
    (hf : Function.Surjective f) (K H : Subgroup Q) [(K.subgroupOf H).Normal] :
    IsoClass.mk (H.comap f ⧸ (K.comap f).subgroupOf (H.comap f)) =
      IsoClass.mk (H ⧸ K.subgroupOf H) :=
  IsoClass.mk_eq_mk_of_mulEquiv (f.comapSubquotientEquivOfSurjective hf K H)

/-- The factors of the extension of a composition series of `G ⧸ N` by one of `N` are the factors
of the two series: pushing into `G` and pulling back along `G → G ⧸ N` preserve factors. -/
theorem factors_extension [Finite G] (t : GroupCompositionSeries N)
    (s : GroupCompositionSeries (G ⧸ N)) : (t.extension s).factors = t.factors + s.factors := by
  rw [factors_def, factors_def, factors_def]
  -- The extension is a `smash`, whose length is `t.length + s.length` by definition.
  refine (Fin.univ_val_map_add (m := t.length) (n := s.length) _).trans ?_
  congr 1 <;> refine Multiset.map_congr rfl fun i _ ↦ ?_
  · refine (mk_quotient_congr (H' := (t i.castSucc).map N.subtype)
      (K' := (t i.succ).map N.subtype) ?_ ?_).trans
      (IsoClass.mk_eq_mk_of_mulEquiv
        (Subgroup.mapSubtypeSubquotientEquiv (t i.castSucc) (t i.succ)).symm)
    exacts [extension_castAdd t s i, extension_succ_castAdd t s i]
  · refine (mk_quotient_congr (H' := (s i.castSucc).comap (mk' N))
      (K' := (s i.succ).comap (mk' N)) ?_ ?_).trans
      (mk_comap_quotient (mk' N) (mk'_surjective N) (s i.castSucc) (s i.succ))
    exacts [extension_natAdd t s i, extension_succ_natAdd t s i]

end GroupCompositionSeries

variable [Finite G]

/-- **Composition factors are additive**: for a normal subgroup `N` of a finite group `G`, the
factors of a composition series of `G ⧸ N` together with those of a composition series of `N` are
the factors of any composition series of `G`. -/
theorem GroupCompositionSeries.factors_add (N : Subgroup G) [N.Normal]
    (s : GroupCompositionSeries (G ⧸ N)) (t : GroupCompositionSeries N)
    (u : GroupCompositionSeries G) : s.factors + t.factors = u.factors := by
  rw [add_comm, ← t.factors_extension s]
  exact factors_eq _ _

end Extension

section CompositionLength

variable [Finite G]

variable (G) in
/-- The **composition factors** of a finite group: the factors of any of its composition series,
well defined by `TauCeti.GroupCompositionSeries.factors_eq`. -/
noncomputable def compositionFactors : Multiset IsoClass :=
  (nonempty_groupCompositionSeries (G := G)).some.factors

variable (G) in
/-- The **composition length** `ℓ(G)` of a finite group: the number of its composition factors,
which is the length of any of its composition series. -/
noncomputable def compositionLength : ℕ :=
  Multiset.card (compositionFactors G)

/-- The composition length is the number of composition factors. -/
@[simp]
theorem card_compositionFactors : Multiset.card (compositionFactors G) = compositionLength G :=
  (rfl)

/-- Every composition series of a finite group has the composition factors of the group as its
factors. -/
theorem GroupCompositionSeries.factors_eq_compositionFactors (s : GroupCompositionSeries G) :
    s.factors = compositionFactors G :=
  factors_eq _ _

/-- Every composition series of a finite group has the composition length of the group as its
length. -/
theorem GroupCompositionSeries.length_eq_compositionLength (s : GroupCompositionSeries G) :
    s.length = compositionLength G := by
  rw [← card_compositionFactors, ← s.factors_eq_compositionFactors, card_factors]

/-- The composition factors of a finite group `G` are those of a normal subgroup `N` together with
those of `G ⧸ N`. -/
theorem compositionFactors_quotient_add (N : Subgroup G) [N.Normal] :
    compositionFactors (G ⧸ N) + compositionFactors N = compositionFactors G :=
  GroupCompositionSeries.factors_add N _ _ _

/-- The composition length is additive: `ℓ(G ⧸ N) + ℓ(N) = ℓ(G)` for a normal subgroup `N` of a
finite group `G`. -/
theorem compositionLength_quotient_add (N : Subgroup G) [N.Normal] :
    compositionLength (G ⧸ N) + compositionLength N = compositionLength G := by
  rw [← card_compositionFactors, ← card_compositionFactors, ← card_compositionFactors,
    ← Multiset.card_add, compositionFactors_quotient_add]

/-- The composition series of `G` whose terms are the preimages of the terms of a composition
series of `H` under an isomorphism `e : G ≃* H`. -/
private def GroupCompositionSeries.comapMulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (s : GroupCompositionSeries H) : GroupCompositionSeries G where
  toRelSeries := s.toRelSeries.map (comapHom (e : G →* H) e.surjective)
  head_eq_bot := by
    simpa [s.head_eq_bot] using (MonoidHom.ker_eq_bot_iff _).2 e.injective
  last_eq_top := by simp [s.last_eq_top]

/-- Pulling a composition series back along an isomorphism does not change its factors. -/
private theorem GroupCompositionSeries.factors_comapMulEquiv {H : Type*} [Group H] [Finite H]
    (e : G ≃* H) (s : GroupCompositionSeries H) : (s.comapMulEquiv e).factors = s.factors := by
  -- The pulled-back series has the length of `s` and the preimages of its terms, by definition of
  -- `RelSeries.map`; restating this lets both sides be indexed by `Fin s.length`.
  change (Finset.univ.val.map fun i : Fin s.length ↦
    IsoClass.mk ((s i.succ).comap (e : G →* H) ⧸
      ((s i.castSucc).comap (e : G →* H)).subgroupOf ((s i.succ).comap (e : G →* H)))) = _
  rw [factors_def]
  exact Multiset.map_congr rfl fun i _ ↦
    mk_comap_quotient (e : G →* H) e.surjective (s i.castSucc) (s i.succ)

/-- Isomorphic finite groups have the same composition factors. -/
theorem compositionFactors_congr {H : Type*} [Group H] [Finite H] (e : G ≃* H) :
    compositionFactors G = compositionFactors H := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := H)
  rw [← s.factors_eq_compositionFactors, ← (s.comapMulEquiv e).factors_eq_compositionFactors,
    s.factors_comapMulEquiv]

/-- Isomorphic finite groups have the same composition length. -/
theorem compositionLength_congr {H : Type*} [Group H] [Finite H] (e : G ≃* H) :
    compositionLength G = compositionLength H := by
  rw [← card_compositionFactors, compositionFactors_congr e, card_compositionFactors]

/-- For subgroups `A ≤ B` of a finite group with `A` normal in `B`, the composition factors of `B`
are those of `A` together with those of `B ⧸ A`. -/
theorem compositionFactors_quotient_subgroupOf_add {A B : Subgroup G} (h : A ≤ B)
    [(A.subgroupOf B).Normal] :
    compositionFactors (B ⧸ A.subgroupOf B) + compositionFactors A = compositionFactors B := by
  rw [← compositionFactors_congr (Subgroup.subgroupOfEquivOfLe h), compositionFactors_quotient_add]

/-- The composition factors of a quotient `G ⧸ M` of a finite group occur among those of every
larger quotient `G ⧸ N` with `N ≤ M`: by the third isomorphism theorem, `G ⧸ M` is the quotient of
`G ⧸ N` by `M ⧸ N`. -/
theorem compositionFactors_quotient_le_of_le {N M : Subgroup G} [N.Normal] [M.Normal]
    (h : N ≤ M) : compositionFactors (G ⧸ M) ≤ compositionFactors (G ⧸ N) := by
  rw [← compositionFactors_quotient_add (M.map (QuotientGroup.mk' N)),
    compositionFactors_congr (QuotientGroup.quotientQuotientEquivQuotient N M h)]
  exact Multiset.le_add_right _ _

/-- A finite group has composition length `0` exactly when it is trivial. -/
theorem compositionLength_eq_zero_iff : compositionLength G = 0 ↔ Subsingleton G := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := G)
  rw [← s.length_eq_compositionLength, ← Subgroup.subsingleton_iff]
  refine ⟨fun h ↦ subsingleton_of_bot_eq_top ?_, fun _ ↦ ?_⟩
  · rw [← s.head_eq_bot, ← s.last_eq_top]
    exact RelSeries.subsingleton_of_length_eq_zero h (RelSeries.head_mem _) (RelSeries.last_mem _)
  · by_contra h
    have h0 : (0 : Fin (s.length + 1)) < Fin.last s.length :=
      Fin.lt_def.2 (by simpa using Nat.pos_of_ne_zero h)
    exact (s.strictMono h0).ne (Subsingleton.elim _ _)

/-- A finite group has no composition factors exactly when it is trivial. -/
theorem compositionFactors_eq_zero_iff : compositionFactors G = 0 ↔ Subsingleton G := by
  rw [← Multiset.card_eq_zero, card_compositionFactors, compositionLength_eq_zero_iff]

/-- A composition series of length one has the group itself as its only factor. -/
private theorem GroupCompositionSeries.factors_eq_singleton_of_length_eq_one
    (s : GroupCompositionSeries G) (h : s.length = 1) : s.factors = {IsoClass.mk G} := by
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 (h ▸ s.card_factors)
  obtain ⟨i, rfl⟩ := mem_factors.1 (hc ▸ Multiset.mem_singleton_self c)
  obtain ⟨h₀, h₁⟩ := s.eq_bot_and_eq_top_of_length_eq_one h i
  rw [hc, IsoClass.mk_eq_mk_of_mulEquiv (Subgroup.subquotientEquivOfEqTopOfEqBot h₁ h₀)]

/-- The composition factors of a finite simple group consist of the group itself. -/
theorem compositionFactors_of_isSimpleGroup [IsSimpleGroup G] :
    compositionFactors G = {IsoClass.mk G} := by
  let s : GroupCompositionSeries G :=
    ⟨(RelSeries.singleton _ ⊥).snoc ⊤ (by simpa using Subgroup.isCompositionStep_bot_top),
      by simp, by simp⟩
  rw [← s.factors_eq_compositionFactors]
  exact s.factors_eq_singleton_of_length_eq_one (by simp [s])

/-- A finite group has composition length `1` exactly when it is simple. -/
theorem compositionLength_eq_one_iff : compositionLength G = 1 ↔ IsSimpleGroup G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ by
    rw [← card_compositionFactors, compositionFactors_of_isSimpleGroup, Multiset.card_singleton]⟩
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := G)
  rw [← s.length_eq_compositionLength] at h
  let i : Fin s.length := ⟨0, by omega⟩
  obtain ⟨h₀, h₁⟩ := s.eq_bot_and_eq_top_of_length_eq_one h i
  have := s.isSimpleGroup_quotient i
  exact (Subgroup.subquotientEquivOfEqTopOfEqBot h₁ h₀).symm.isSimpleGroup

end CompositionLength

end TauCeti
