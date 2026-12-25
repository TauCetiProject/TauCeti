/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Data.List.Infix

/-!
# `1`-generic sets

A finite binary string `σ : List Bool` is a finite amount of information about a set of naturals,
and `G.ExtendsBits σ` says that `G` agrees with it. A set `G` is **`1`-generic** when every c.e. set
`W` of strings is decided by such finite information: some initial segment of `G` lies in `W`, or
has no extension in `W`. Equivalently, `G` meets every c.e. set of strings that is dense along `G`.

A property of `G` that some string forces, and whose forcing strings form a c.e. set, can therefore
be read off from a finite part of `G`. This is what makes `1`-generic sets a common source of
examples in the Turing degrees: one genericity hypothesis replaces the separate requirements of
many finite-extension constructions. This file contains the definition, its reformulations, and the
first consequence: a `1`-generic set is infinite and is not c.e., hence not computable.

## Main definitions

* `Set.IsOneGeneric`: the `1`-generic sets.

## Main results

* `Set.isOneGeneric_iff_exists_map_range`: the definition in terms of the initial segments of the
  characteristic function of `G`.
* `Set.isOneGeneric_iff_forall_dense`: `G` is `1`-generic exactly when it meets every c.e. set of
  strings that is dense along `G`.
* `Set.IsOneGeneric.inter_nonempty`, `Set.IsOneGeneric.not_subset`: a `1`-generic set meets every
  infinite c.e. set, and contains none.
* `Set.IsOneGeneric.infinite`: a `1`-generic set is infinite.
* `Set.IsOneGeneric.not_rePred`, `Set.IsOneGeneric.not_computablePred`: a `1`-generic set is not
  c.e., and in particular is not computable; `Set.IsOneGeneric.not_rePred_compl`: neither is its
  complement c.e.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Chapter 6.2.
* C. G. Jockusch, *Degrees of generic sets*, in: Recursion Theory: its Generalisations and
  Applications, London Math. Soc. Lecture Note Ser. 45, Cambridge University Press, 1980, 110–139.
-/

public section

namespace Set

variable {G : Set ℕ}

/-- A set `G` is **`1`-generic** when, for every c.e. set `W` of binary strings, some initial
segment of `G` lies in `W` or has no extension in `W`. -/
def IsOneGeneric (G : Set ℕ) : Prop :=
  ∀ ⦃W : Set (List Bool)⦄, REPred (· ∈ W) →
    ∃ σ, G.ExtendsBits σ ∧ (σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ)

/-- Unfolding `Set.IsOneGeneric`. -/
theorem isOneGeneric_def : G.IsOneGeneric ↔ ∀ ⦃W : Set (List Bool)⦄, REPred (· ∈ W) →
    ∃ σ, G.ExtendsBits σ ∧ (σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ) :=
  Iff.rfl

/-- `G` is `1`-generic exactly when, for every c.e. set `W` of strings, there is a length `n` such
that the initial segment of length `n` of the characteristic function of `G` lies in `W` or has no
extension in `W`. -/
theorem isOneGeneric_iff_exists_map_range [DecidablePred (· ∈ G)] :
    G.IsOneGeneric ↔ ∀ ⦃W : Set (List Bool)⦄, REPred (· ∈ W) →
      ∃ n, (List.range n).map (fun z => decide (z ∈ G)) ∈ W ∨
        ∀ τ ∈ W, ¬(List.range n).map (fun z => decide (z ∈ G)) <+: τ := by
  refine forall₂_congr fun W _ => ⟨fun ⟨σ, hσ, h⟩ => ⟨σ.length, ?_⟩,
    fun ⟨n, h⟩ => ⟨_, G.extendsBits_map_range n, h⟩⟩
  rwa [← (hσ.prefix_map_range le_rfl).eq_of_length (by simp)]

/-- **Meeting dense c.e. sets.** `G` is `1`-generic exactly when it has an initial segment in every
c.e. set `W` of strings that is dense along `G`, that is, contains an extension of each initial
segment of `G`. -/
theorem isOneGeneric_iff_forall_dense :
    G.IsOneGeneric ↔ ∀ ⦃W : Set (List Bool)⦄, REPred (· ∈ W) →
      (∀ σ, G.ExtendsBits σ → ∃ τ ∈ W, σ <+: τ) → ∃ σ ∈ W, G.ExtendsBits σ := by
  refine forall₂_congr fun W _ => ⟨fun ⟨σ, hσ, h⟩ hd => ?_, fun h => ?_⟩
  · obtain ⟨τ, hτ, hστ⟩ := hd σ hσ
    exact ⟨σ, h.resolve_right fun hn => hn τ hτ hστ, hσ⟩
  · by_contra! hW
    obtain ⟨σ, hσW, hσ⟩ := h fun σ hσ => (hW σ hσ).2
    exact (hW σ hσ).1 hσW

namespace IsOneGeneric

/-- A `1`-generic set has an initial segment in every c.e. set of strings that contains an extension
of each of its initial segments. -/
theorem exists_mem_extendsBits (hG : G.IsOneGeneric) {W : Set (List Bool)} (hW : REPred (· ∈ W))
    (hd : ∀ σ, G.ExtendsBits σ → ∃ τ ∈ W, σ <+: τ) : ∃ σ ∈ W, G.ExtendsBits σ :=
  isOneGeneric_iff_forall_dense.1 hG hW hd

/-- On an infinite c.e. set, the characteristic function of a `1`-generic set takes both values. -/
private theorem exists_mem_iff (hG : G.IsOneGeneric) {S : Set ℕ} (hS : REPred (· ∈ S))
    (hinf : S.Infinite) (b : Bool) : ∃ x ∈ S, x ∈ G ↔ b = true := by
  have hW : REPred (· ∈ {σ : List Bool | ∃ x, x ∈ S ∧ σ[x]? = some b}) :=
    REPred.exists (r := fun p : List Bool × ℕ => p.2 ∈ S ∧ p.1[p.2]? = some b) <|
      REPred.and (hS.comp Computable.snd)
        (Primrec.eq.comp Primrec.list_getElem? (Primrec.const (some b))).computablePred.to_re
  obtain ⟨σ, ⟨x, hxS, hx⟩, hσ⟩ := hG.exists_mem_extendsBits hW fun σ _ => by
    obtain ⟨x, hxS, hx⟩ := hinf.exists_gt σ.length
    obtain ⟨τ, hτ, hτx⟩ := σ.exists_prefix_getElem?_eq_some hx.le b
    exact ⟨τ, ⟨x, hxS, hτx⟩, hτ⟩
  exact ⟨x, hxS, hσ.mem_iff hx⟩

/-- A `1`-generic set meets every infinite c.e. set. -/
theorem inter_nonempty (hG : G.IsOneGeneric) {S : Set ℕ} (hS : REPred (· ∈ S))
    (hinf : S.Infinite) : (G ∩ S).Nonempty :=
  (hG.exists_mem_iff hS hinf true).imp fun _ h => ⟨h.2.2 rfl, h.1⟩

/-- A `1`-generic set contains no infinite c.e. set. -/
theorem not_subset (hG : G.IsOneGeneric) {S : Set ℕ} (hS : REPred (· ∈ S)) (hinf : S.Infinite) :
    ¬S ⊆ G := fun hSG => by
  obtain ⟨x, hxS, hx⟩ := hG.exists_mem_iff hS hinf false
  simpa using hx.1 (hSG hxS)

/-- A `1`-generic set is infinite. -/
protected theorem infinite (hG : G.IsOneGeneric) : G.Infinite := fun hfin => by
  simpa using hG.inter_nonempty (S := Gᶜ) hfin.computablePred.not.to_re hfin.infinite_compl

/-- **No `1`-generic set is c.e.** -/
theorem not_rePred (hG : G.IsOneGeneric) : ¬REPred (· ∈ G) := fun h =>
  hG.not_subset h hG.infinite Subset.rfl

/-- No `1`-generic set is computable. -/
theorem not_computablePred (hG : G.IsOneGeneric) : ¬ComputablePred (· ∈ G) := fun h =>
  hG.not_rePred h.to_re

/-- The complement of a `1`-generic set is not c.e. -/
theorem not_rePred_compl (hG : G.IsOneGeneric) : ¬REPred (· ∈ Gᶜ) := fun h => by
  have hinf : Gᶜ.Infinite := Infinite.of_not_computablePred fun hc =>
    hG.not_computablePred (hc.not.of_eq fun _ => not_not)
  simpa using hG.inter_nonempty h hinf

end IsOneGeneric

end Set
