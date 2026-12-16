/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Basic
public import TauCeti.ModelTheory.Counting.Classes

/-!
# Counting one-element models

The sentence `TauCeti.oneElementSentence L` says that there is exactly one element. All its
countable models sit on the finite tier `Fin 1`, where a configuration is one truth value for each
relation symbol and isomorphism is equality, since the only permutation of a one-element carrier
is the identity. So in a relational language `L` the sentence has `2 ^ #(Σ n, L.Relations n)`
countable models up to isomorphism, and perfectly many exactly when `L` has infinitely many
relation symbols.

This is the basic example of a sentence whose countable models are invisible on the tier `ℕ`:
counting only models on `ℕ` finds none, while the one-element models alone can form a perfect set.
It also shows what the countability of the language buys in the counting theorems. With countably
infinitely many relation symbols the sentence has `𝔠` countable models, the bound of
`TauCeti.countableModelCount_le_continuum`. With at least `𝔠` many, for instance unary
predicates indexed by the reals, it has more than `𝔠`.

## Main results

* `TauCeti.realize_oneElementSentence_iff`: the sentence holds exactly on carriers of cardinality
  one.
* `TauCeti.countableModelCount_oneElementSentence`: it has `2 ^ #(Σ n, L.Relations n)` countable
  models.
* `TauCeti.hasPerfectlyManyCountableModels_oneElementSentence_iff`: it has perfectly many
  countable models exactly when `L` has infinitely many relation symbols.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace TauCeti

open RelationalConfiguration

variable {L : Language.{u, v}}

variable (L) in
/-- The sentence asserting that there is exactly one element. -/
def oneElementSentence : L.Sentenceω :=
  (Sentence.cardGe L 1).toInf ⊓ (Sentence.cardGe L 2).toInf.not

/-- The one-element sentence holds exactly on carriers of cardinality one, in every universe. -/
@[simp]
theorem realize_oneElementSentence_iff {M : Type w} [L.Structure M] :
    SentenceInf.Realize (oneElementSentence L) M ↔ #M = 1 := by
  simp only [oneElementSentence, SentenceInf.realize_inf, SentenceInf.realize_not,
    Sentence.realize_toInf, Sentence.realize_cardGe, Nat.cast_one, Nat.cast_ofNat, not_le]
  -- Express `2` as a successor to apply the cardinal bound for a finite successor.
  rw [show (2 : Cardinal) = (1 : ℕ) + 1 by norm_num, Cardinal.lt_natCast_add_one_iff]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => by simp [h]⟩

variable [L.IsRelational]

/-- Every configuration on the one-element carrier is a model of the one-element sentence. -/
@[simp]
theorem modelsOf_oneElementSentence_fin_one :
    modelsOf (V := Fin 1) (oneElementSentence L) = Set.univ := by
  ext c
  simp

/-- The one-element sentence has no models on the countably infinite carrier `ℕ`. -/
@[simp]
theorem modelsOf_oneElementSentence_nat : modelsOf (V := ℕ) (oneElementSentence L) = ∅ := by
  ext c
  simp [one_lt_aleph0.ne']

/-- No finite carrier other than `Fin 1` carries a model of the one-element sentence, including
the empty carrier. -/
@[simp]
theorem modelsOf_oneElementSentence_fin {n : ℕ} (hn : n ≠ 1) :
    modelsOf (V := Fin n) (oneElementSentence L) = ∅ := by
  ext c
  simp [hn]

/-- On `Fin 1` the one-element sentence has `2 ^ #(Σ n, L.Relations n)` models up to isomorphism:
every configuration, one truth value for each relation symbol, is a model, and no two are
isomorphic. -/
theorem mk_quotient_isoSetoidOn_fin_one_oneElementSentence :
    #(Quotient (isoSetoidOn (Fin 1) (oneElementSentence L))) = 2 ^ #(Σ n, L.Relations n) := by
  -- A one-element carrier admits exactly one tuple of each arity.
  have hcodes : #(RelationalConfiguration L (Fin 1)) = 2 ^ #(Σ n, L.Relations n) := by
    have e : Atom L (Fin 1) ≃ Σ n, L.Relations n :=
      Equiv.sigmaCongrRight fun n => Equiv.prodUnique (L.Relations n) (Fin n → Fin 1)
    rw [mk_eq_two_power, mk_congr e]
  refine le_antisymm (mk_quotient_le.trans ((mk_subtype_le _).trans hcodes.le)) ?_
  rw [← hcodes]
  refine mk_le_of_injective (f := fun c => Quotient.mk (isoSetoidOn (Fin 1) (oneElementSentence L))
    ⟨c, by simp⟩) fun c d h => ?_
  exact isoSetoid_iff_eq_of_subsingleton.1 (classIso_apply.1 (Quotient.exact h))

/-- The one-element sentence has `2 ^ #(Σ n, L.Relations n)` countable models up to
isomorphism, all on the tier `Fin 1`. -/
theorem countableModelCount_oneElementSentence :
    countableModelCount (oneElementSentence L) = 2 ^ #(Σ n, L.Relations n) := by
  have hnat : IsEmpty (Quotient (isoSetoidOn ℕ (oneElementSentence L))) :=
    ⟨fun q => Quotient.inductionOn q fun c => by simpa using c.property⟩
  have hfin (n : ℕ) (hn : n ≠ 1) :
      IsEmpty (Quotient (isoSetoidOn (Fin n) (oneElementSentence L))) :=
    ⟨fun q => Quotient.inductionOn q fun c => by simpa [hn] using c.property⟩
  rw [countableModelCount_eq_add_sum, mk_eq_zero, zero_add,
    ← mk_quotient_isoSetoidOn_fin_one_oneElementSentence]
  refine le_antisymm ?_ (le_sum _ 1)
  -- Only the tier `Fin 1` is inhabited, so it already exhausts the classes of all finite tiers.
  rw [← mk_sigma]
  refine mk_le_of_surjective (f := Sigma.mk (β := fun n =>
    Quotient (isoSetoidOn (Fin n) (oneElementSentence L))) 1) fun ⟨n, q⟩ => ?_
  rcases eq_or_ne n 1 with rfl | hn
  · exact ⟨q, rfl⟩
  · exact ((hfin n hn).false q).elim

/-- With infinitely many relation symbols, the one-element models contain a continuous Cantor
family of pairwise non-isomorphic configurations. -/
theorem hasCantorAntichainOn_oneElementSentence_fin_one [Infinite (Σ n, L.Relations n)] :
    (isoSetoid L (Fin 1)).HasCantorAntichainOn (modelsOf (V := Fin 1) (oneElementSentence L)) := by
  -- Spread the bits of `z : ℕ → Bool` over the relation symbols along a surjection onto `ℕ`.
  obtain ⟨g, hg⟩ : ∃ g : (Σ n, L.Relations n) → ℕ, Function.Surjective g :=
    ⟨_, Function.invFun_surjective (Infinite.natEmbedding _).injective⟩
  refine Setoid.hasCantorAntichainOn_iff.2 ⟨fun z => mk fun a => z (g a.symbol), ?_,
    fun z => by simp, fun z w hzw h => hzw (funext fun k => ?_)⟩
  · exact continuous_iff.2 fun a => by
      simpa only [eval_mk] using continuous_apply (g a.symbol)
  · obtain ⟨⟨n, R⟩, rfl⟩ := hg k
    have h := congr_arg (eval · (atom R default)) (isoSetoid_iff_eq_of_subsingleton.1 h)
    simpa only [eval_mk, Atom.symbol_atom] using h

/-- The one-element sentence has perfectly many countable models exactly when `L` has infinitely
many relation symbols. The perfect set then lies on the tier `Fin 1`. -/
theorem hasPerfectlyManyCountableModels_oneElementSentence_iff :
    HasPerfectlyManyCountableModels (oneElementSentence L) ↔ Infinite (Σ n, L.Relations n) := by
  refine ⟨fun h => ?_, fun _ => HasPerfectlyManyCountableModels.of_fin
    hasCantorAntichainOn_oneElementSentence_fin_one.hasPerfectAntichainOn⟩
  by_contra hinf
  have : Finite (Σ n, L.Relations n) := not_infinite_iff_finite.1 hinf
  have hlt : (2 : Cardinal.{v}) ^ #(Σ n, L.Relations n) < 𝔠 :=
    (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) (lt_aleph0_of_finite _)).trans
      aleph0_lt_continuum
  exact not_lt_of_ge (countableModelCount_oneElementSentence (L := L) ▸
    h.continuum_le_countableModelCount) hlt

end TauCeti
