/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BFTree
public import TauCeti.SetTheory.Descriptive.Antichain

/-!
# Uniform back-and-forth separation of relational configurations

On a countable carrier `V`, two relational configurations are isomorphic precisely when they are
back-and-forth equivalent at every ordinal depth (`isoSetoid_iff_forall_bfEquivSetoid`). Pointwise,
any non-isomorphic pair is therefore separated at some countable depth `β < ω₁`. This file proves
the uniform descriptive counterpart (**uniform back-and-forth separation**): if `S` is an analytic
set of pairs of configurations on `V` containing no isomorphic pair, then a single countable level
`β < ω₁` separates every pair in `S` simultaneously (`exists_uniform_bfSeparation`).

No countability hypothesis is imposed on the relational language `L`, even though
`RelationalConfiguration L V` need not be Polish or metrizable when `L` has uncountably many
relation symbols. Given a surjection `enum : ℕ → V`, we attach to each pair `(c, d)` its **forced
back-and-forth tree** `bfTree enum c d` on the countable alphabet `V × V`
(`TauCeti.ModelTheory.RelationalConfiguration.BFTree`). It is well-founded whenever `c` and `d`
are non-isomorphic, its rank lies strictly above every back-and-forth level at which `c` and `d`
are equivalent, and its node conditions are closed in the product topology for every relational
language `L`. Applying the Lusin–Sierpiński / Kunen–Martin analytic boundedness theorem
(`MeasureTheory.AnalyticSet.exists_treeRank_lt_omega_one_of_isClosed`) bounds the tree ranks
strictly below `ω₁` across `S`.

Two consequences follow directly from uniform separation:

* **Asymptotic back-and-forth saturation of analytic and Borel splits.** If `B` and `C \ B` are
  analytic and `B` is closed under isomorphism into `C`, applying uniform separation to
  `B ×ˢ (C \ B)` produces a countable threshold `α < ω₁` above which `bfEquivSetoid L V β` cannot
  cross from `B` into `C \ B` (`exists_bfLevel_saturated_of_analyticSet`, together with the
  two-sided equivalence `exists_bfLevel_mem_iff_of_analyticSet` and its Borel specialization
  `exists_bfLevel_mem_iff_of_measurableSet`).
* **Absence of Cantor antichains and thinness from countable back-and-forth quotients.** If `A`
  meets only countably many classes of `bfEquivSetoid L V α` at every countable level `α < ω₁`,
  then `A` carries no Cantor antichain for isomorphism
  (`not_hasCantorAntichainOn_of_countable_bfEquivSetoid`), unconditionally on `L` and `A`: the
  off-diagonal of the continuous image of Cantor space is analytic and disjoint from isomorphism,
  so one countable level would separate the entire Cantor copy and inject `ℕ → Bool` into a
  countable quotient. When `L` has countably many relation symbols of each arity,
  `RelationalConfiguration L V` is Polish and `A` is therefore thin
  (`isThinOn_of_countable_bfEquivSetoid`).

## Main results

* `TauCeti.RelationalConfiguration.exists_uniform_bfSeparation`: an analytic set of non-isomorphic
  pairs on a countable carrier is uniformly separated at a single countable back-and-forth level.
* `TauCeti.RelationalConfiguration.exists_uniform_bfSeparation_prod`: two analytic classes with no
  isomorphic members are separated at a single countable back-and-forth level.
* `TauCeti.RelationalConfiguration.exists_bfLevel_saturated_of_analyticSet`,
  `TauCeti.RelationalConfiguration.exists_bfLevel_mem_iff_of_analyticSet`, and
  `TauCeti.RelationalConfiguration.exists_bfLevel_mem_iff_of_measurableSet`: asymptotic saturation
  of isomorphism-invariant analytic and relatively Borel splits.
* `TauCeti.RelationalConfiguration.not_hasCantorAntichainOn_of_countable_bfEquivSetoid` and
  `TauCeti.RelationalConfiguration.isThinOn_of_countable_bfEquivSetoid`: countable level quotients
  forbid Cantor antichains unconditionally and force thinness in countable vocabularies.

## References

* David Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press, 2016.
* Antonio Montalbán, *Computable Structure Theory: Beyond the Arithmetic*, Cambridge University
  Press, 2021, Part 2, Chapter XII.
* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 31.1.
* The forced back-and-forth tree argument, analytic split saturation, and the off-diagonal
  Cantor-antichain obstruction follow `InfinitaryLogic/Descriptive/BFSeparation.lean`,
  `InfinitaryLogic/Descriptive/BFConcentration.lean`, and
  `InfinitaryLogic/Descriptive/BFScattered.lean` in Cameron Freer's `cameronfreer/infinitary-logic`
  (checkpoint `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, Apache-2.0), generalized here to
  arbitrary relational languages without countability hypotheses on the vocabulary and to arbitrary
  countable carriers and ordinal universes.
-/

public section

universe u v w o

open Cardinal Descriptive Descriptive.Tree FirstOrder FirstOrder.Language MeasureTheory Ordinal Set

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

/-! ### Uniform back-and-forth separation -/

/-- **Uniform back-and-forth separation.** Let `S` be an analytic set of pairs of relational
configurations on a countable carrier `V` containing no isomorphic pair. Then there is a single
countable ordinal `β < ω₁` such that no pair in `S` is back-and-forth equivalent at depth `β`. No
countability hypothesis on `L` is required, and `β` may be chosen in any ordinal universe `o`. -/
theorem exists_uniform_bfSeparation [Countable V]
    {S : Set (RelationalConfiguration L V × RelationalConfiguration L V)}
    (hS : AnalyticSet S) (hdisj : ∀ p ∈ S, ¬ isoSetoid L V p.1 p.2) :
    ∃ β : Ordinal.{o}, β < ω₁ ∧ ∀ p ∈ S, ¬ bfEquivSetoid L V β p.1 p.2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, Ordinal.omega_pos 1,
      fun p hp h0 => hdisj p hp (isoSetoid_iff_bfEquivSetoid_of_isEmpty.mpr h0)⟩
  · obtain ⟨enum, henum⟩ := exists_surjective_nat V
    obtain ⟨βw, hβw, hbound⟩ :=
      hS.exists_treeRank_lt_omega_one_of_isClosed (fun p => bfTree enum p.1 p.2)
        (fun p hp => (isWellFounded_bfTree_iff henum).2 (hdisj p hp))
        (isClosed_setOf_mem_bfTree enum)
    have hβw' : βw < Ordinal.lift.{w, 0} (ω₁ : Ordinal.{0}) := by
      rwa [Ordinal.lift_eq_omega_one.mpr rfl]
    obtain ⟨β₀, hβ₀, hβ₀_eq⟩ := Ordinal.lt_lift_iff.mp hβw'
    refine ⟨Ordinal.lift.{o, 0} β₀, Ordinal.lift_lt_omega_one.mpr hβ₀, fun p hp hbf => ?_⟩
    have hlt := lt_rank_bfTree ((isWellFounded_bfTree_iff henum).2 (hdisj p hp))
      (γ := Ordinal.lift.{w, 0} β₀) (by rw [bfEquivSetoid_lift] at hbf ⊢; exact hbf)
    exact (hlt.trans_le (hβ₀_eq ▸ (hbound p hp).le)).false

/-- **Uniform back-and-forth separation of two classes.** If `B` and `C` are analytic sets of
configurations on a countable carrier `V` and no member of `B` is isomorphic to a member of `C`,
then a single countable ordinal `β < ω₁` makes no member of `B` back-and-forth equivalent at depth
`β` to a member of `C`. -/
theorem exists_uniform_bfSeparation_prod [Countable V] {B C : Set (RelationalConfiguration L V)}
    (hB : AnalyticSet B) (hC : AnalyticSet C) (hdisj : ∀ c ∈ B, ∀ d ∈ C, ¬ isoSetoid L V c d) :
    ∃ β : Ordinal.{o}, β < ω₁ ∧ ∀ c ∈ B, ∀ d ∈ C, ¬ bfEquivSetoid L V β c d := by
  obtain ⟨β, hβ, hsep⟩ := exists_uniform_bfSeparation.{u, v, w, o} (hB.prod hC)
    fun p hp => hdisj p.1 hp.1 p.2 hp.2
  exact ⟨β, hβ, fun c hc d hd => hsep (c, d) ⟨hc, hd⟩⟩

/-! ### Asymptotic saturation of analytic and Borel splits -/

/-- **Back-and-forth saturation of an analytic split** (one-sided form). Let `V` be countable and
suppose `B` and `C \ B` are analytic sets of configurations on `V` such that isomorphism cannot
carry a point of `B` to a point of `C \ B`. Then from some countable level `α < ω₁` onward, no
`bfEquivSetoid L V β`-step carries a point of `B` into `C \ B`. -/
theorem exists_bfLevel_saturated_of_analyticSet [Countable V]
    {B C : Set (RelationalConfiguration L V)}
    (hB : AnalyticSet B) (hCB : AnalyticSet (C \ B))
    (hinv : ∀ b ∈ B, ∀ c ∈ C, isoSetoid L V b c → c ∈ B) :
    ∃ α : Ordinal.{o}, α < ω₁ ∧
      ∀ β ≥ α, ∀ b ∈ B, ∀ c ∈ C, bfEquivSetoid L V β b c → c ∈ B := by
  obtain ⟨α, hα, hsep⟩ := exists_uniform_bfSeparation.{u, v, w, o} (hB.prod hCB)
    fun p ⟨hb, hc, hnotB⟩ hiso => hnotB (hinv p.1 hb p.2 hc hiso)
  refine ⟨α, hα, fun β hαβ b hb c hc hbc => by_contra fun hnotB => ?_⟩
  exact hsep (b, c) ⟨hb, hc, hnotB⟩ (bfEquivSetoid_anti hαβ hbc)

/-- **Back-and-forth saturation of an analytic split** (two-sided form). If `C ∩ B` and `C \ B` are
analytic and `B` is closed under isomorphism within `C`, then from some countable level `α < ω₁`
onward, `bfEquivSetoid L V β`-equivalent members of `C` lie on the same side of `B`. -/
theorem exists_bfLevel_mem_iff_of_analyticSet [Countable V]
    {B C : Set (RelationalConfiguration L V)}
    (hCB : AnalyticSet (C ∩ B)) (hCdiff : AnalyticSet (C \ B))
    (hinv : ∀ c ∈ C, ∀ d ∈ C, isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ α : Ordinal.{o}, α < ω₁ ∧
      ∀ β ≥ α, ∀ c ∈ C, ∀ d ∈ C, bfEquivSetoid L V β c d → (c ∈ B ↔ d ∈ B) := by
  have hdiff : C \ (C ∩ B) = C \ B := by ext; simp
  obtain ⟨α, hα, hsat⟩ := exists_bfLevel_saturated_of_analyticSet.{u, v, w, o} hCB (hdiff ▸ hCdiff)
    fun b ⟨hbC, hbB⟩ c hc hiso => ⟨hc, hinv b hbC c hc hiso hbB⟩
  refine ⟨α, hα, fun β hαβ c hc d hd hcd => ⟨fun hcB => ?_, fun hdB => ?_⟩⟩
  · exact (hsat β hαβ c ⟨hc, hcB⟩ d hd hcd).2
  · exact (hsat β hαβ d ⟨hd, hdB⟩ c hc ((bfEquivSetoid L V β).symm hcd)).2

/-- **Back-and-forth saturation of a Borel cut of an analytic class.** On a countable carrier in a
vocabulary with countably many relation symbols of each arity, if `C` is analytic, `B` is Borel,
and `B` is closed under isomorphism within `C`, then from some countable level `α < ω₁` onward,
`bfEquivSetoid L V β`-equivalent members of `C` lie on the same side of `B`. -/
theorem exists_bfLevel_mem_iff_of_measurableSet [Countable V] [∀ n, Countable (L.Relations n)]
    {B C : Set (RelationalConfiguration L V)}
    (hC : AnalyticSet C) (hB : MeasurableSet B)
    (hinv : ∀ c ∈ C, ∀ d ∈ C, isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ α : Ordinal.{o}, α < ω₁ ∧
      ∀ β ≥ α, ∀ c ∈ C, ∀ d ∈ C, bfEquivSetoid L V β c d → (c ∈ B ↔ d ∈ B) :=
  exists_bfLevel_mem_iff_of_analyticSet (hC.inter_measurableSet hB)
    (@Set.sdiff_eq _ C B ▸ hC.inter_measurableSet hB.compl) hinv

/-! ### Cantor antichains and thinness from countable level quotients -/

/-- **Countable level quotients forbid Cantor antichains.** On a countable carrier `V`, if a set
`A` of configurations meets only countably many classes of `bfEquivSetoid L V α` at every countable
level `α < ω₁`, then `A` carries no Cantor antichain for isomorphism. No definability or invariance
of `A`, and no countability hypothesis on `L`, is assumed. -/
theorem not_hasCantorAntichainOn_of_countable_bfEquivSetoid [Countable V]
    {A : Set (RelationalConfiguration L V)}
    (hA : ∀ α : Ordinal.{o}, α < ω₁ →
      Countable (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : A → _)))) :
    ¬ (isoSetoid L V).HasCantorAntichainOn A := by
  intro hcantor
  obtain ⟨f, hf, hrange, hinj, hnoniso⟩ := hcantor.exists_injective
  have : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → Bool) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  have hoff : AnalyticSet (range f).offDiag := (analyticSet_range_of_polishSpace hf).offDiag
  have hdisj : ∀ p ∈ (range f).offDiag, ¬ isoSetoid L V p.1 p.2 := by
    rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hne⟩
    exact hnoniso a b (fun hab => hne (congrArg f hab))
  obtain ⟨β, hβ, hsep⟩ := exists_uniform_bfSeparation.{u, v, w, o} hoff hdisj
  have hcantorβ : (bfEquivSetoid L V β).HasCantorAntichainOn A :=
    Setoid.hasCantorAntichainOn_iff.mpr
      ⟨f, hf, fun a => hrange (mem_range_self a),
        fun a b hab => hsep (f a, f b) ⟨mem_range_self a, mem_range_self b, hinj.ne hab⟩⟩
  have hcont : 𝔠 ≤ #(Quotient ((bfEquivSetoid L V β).comap (Subtype.val : A → _))) :=
    hcantorβ.continuum_le_mk_quotient_comap
  have := hA β hβ
  have hle : #(Quotient ((bfEquivSetoid L V β).comap (Subtype.val : A → _))) ≤ ℵ₀ :=
    mk_le_aleph0
  exact Cardinal.aleph0_lt_continuum.not_ge (hcont.trans hle)

/-- **Countable level quotients imply thinness.** On a countable carrier `V` in a vocabulary with
countably many relation symbols of each arity, any set `A` of configurations meeting countably many
classes at every countable back-and-forth level is thin for isomorphism. -/
theorem isThinOn_of_countable_bfEquivSetoid [Countable V] [∀ n, Countable (L.Relations n)]
    {A : Set (RelationalConfiguration L V)}
    (hA : ∀ α : Ordinal.{o}, α < ω₁ →
      Countable (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : A → _)))) :
    (isoSetoid L V).IsThinOn A :=
  Setoid.isThinOn_iff_not_hasCantorAntichainOn.mpr
    (not_hasCantorAntichainOn_of_countable_bfEquivSetoid hA)

end TauCeti.RelationalConfiguration
