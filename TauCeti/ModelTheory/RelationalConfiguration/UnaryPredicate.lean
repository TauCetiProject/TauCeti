/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.EZero
public import TauCeti.ModelTheory.Scott.Unary
import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism

/-!
# Codes of one unary predicate

A code of the language of one unary predicate `P` on a carrier `V` is a subset of `V`, the set
`predSet c` of elements at which `P` holds, and relabelling by a permutation moves that set.
Two codes are isomorphic exactly when their predicate sets, and the complements of those, have the
same cardinalities. On a countable carrier these are the pairs `(|P|, |¬P|)` of elements of `ℕ∞`, so
there are only countably many isomorphism classes; each is Borel, so isomorphism is smooth, and
every code has Scott height at most `ω`.

These codes sit at the bottom of the Borel reducibility order of isomorphism relations, and `E₀`
lies strictly between them and the Borel complete classes: isomorphism of these codes is Borel
reducible to `E₀` but `E₀` is not Borel reducible to it, while `E₀` is Borel reducible to
isomorphism on every Borel complete class
(`TauCeti.RelationalConfiguration.borelReducible_eZero_of_borelComplete`) and that isomorphism is
not Borel reducible to `E₀`
(`TauCeti.RelationalConfiguration.not_borelReducible_eZero_of_borelComplete`).
In particular no class of codes of one unary predicate is Borel complete.

## Main definitions

* `TauCeti.unaryPredicateLanguage`: the relational language of one unary predicate symbol.
* `TauCeti.RelationalConfiguration.predSet c`: the set of elements at which the predicate holds.

## Main results

* `TauCeti.RelationalConfiguration.isoSetoid_iff_mk_predSet`: two codes are isomorphic exactly
  when the predicate sets and their complements have the same cardinalities.
* `TauCeti.RelationalConfiguration.isoSetoid_iff_encard_predSet`: on a countable carrier, the
  same with sizes in `ℕ∞`.
* `TauCeti.RelationalConfiguration.isSmooth_isoSetoid_unaryPredicateLanguage`: on a countable
  carrier, isomorphism has countably many classes and is smooth.
* `TauCeti.RelationalConfiguration.scottHeight_toStructure_le_omega0`: every code has Scott
  height at most `ω`.
* `TauCeti.RelationalConfiguration.borelReducible_isoSetoid_unaryPredicateLanguage_eZero` and
  `TauCeti.RelationalConfiguration.not_borelReducible_eZero_isoSetoid_unaryPredicateLanguage`:
  isomorphism is Borel reducible to `E₀`, strictly.
* `TauCeti.RelationalConfiguration.not_borelReducible_classIso_isoSetoid_unaryPredicateLanguage`
  and `TauCeti.RelationalConfiguration.not_borelComplete_unaryPredicateLanguage`: isomorphism on
  a Borel complete class is not Borel reducible to isomorphism of these codes, and no class of
  them is Borel complete.

## References

* S. Gao, *Invariant Descriptive Set Theory*, CRC Press, 2009, §5.2 and §13.1.
* H. Friedman and L. Stanley, *A Borel reducibility theory for classes of countable structures*,
  J. Symbolic Logic 54 (1989).
-/

public section

universe u v w

open Cardinal FirstOrder Language Set
open scoped Ordinal

namespace TauCeti

/-- The relation symbols of the language of one unary predicate: a single unary symbol `pred`. -/
inductive UnaryPredicateRel : ℕ → Type
  | pred : UnaryPredicateRel 1

/-- The relational language with a single unary predicate symbol. -/
@[expose] def unaryPredicateLanguage : Language.{0, 0} := ⟨fun _ => Empty, UnaryPredicateRel⟩
  deriving IsRelational

instance (n : ℕ) : Subsingleton (unaryPredicateLanguage.Relations n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

/-- The language of one unary predicate has no relation symbols of arity two or more. -/
instance (n : ℕ) : IsEmpty (unaryPredicateLanguage.Relations (n + 2)) :=
  ⟨by rintro ⟨⟩⟩

namespace RelationalConfiguration

variable {V : Type w}

/-- The atom `P(v)` of the language of one unary predicate. -/
def predAtom (v : V) : Atom unaryPredicateLanguage V :=
  atom (L := unaryPredicateLanguage) UnaryPredicateRel.pred ![v]

/-- The atom `P(v)` is the atom of the predicate symbol at the one-entry tuple `![v]`. -/
theorem predAtom_def (v : V) :
    predAtom v = atom (L := unaryPredicateLanguage) UnaryPredicateRel.pred ![v] :=
  (rfl)

@[simp]
theorem predAtom_map {W : Type*} (f : V → W) (v : V) : (predAtom v).map f = predAtom (f v) :=
  Atom.map_atom_unary f _ v

/-- Every atom of the language of one unary predicate is a predicate atom. -/
@[elab_as_elim]
theorem Atom.induction_predAtom {motive : Atom unaryPredicateLanguage V → Prop}
    (h : ∀ v : V, motive (predAtom v)) (a : Atom unaryPredicateLanguage V) : motive a := by
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    have hx : x = ![x 0] := by
      funext i
      rw [Subsingleton.elim i 0, Matrix.cons_val_fin_one]
    rw [hx]
    exact h (x 0)

/-- The set of elements at which the predicate of a code holds. -/
def predSet (c : RelationalConfiguration unaryPredicateLanguage V) : Set V :=
  {v | c.eval (predAtom v) = true}

@[simp]
theorem mem_predSet {c : RelationalConfiguration unaryPredicateLanguage V} {v : V} :
    v ∈ c.predSet ↔ c.eval (predAtom v) = true :=
  Iff.rfl

/-- A code of one unary predicate is determined by its predicate set. -/
theorem predSet_injective :
    Function.Injective (predSet : RelationalConfiguration unaryPredicateLanguage V → Set V) := by
  intro c d h
  ext a
  induction a using Atom.induction_predAtom with
  | h v => exact Bool.eq_iff_iff.2 (Set.ext_iff.1 h v)

@[simp]
theorem predSet_inj {c d : RelationalConfiguration unaryPredicateLanguage V} :
    c.predSet = d.predSet ↔ c = d :=
  predSet_injective.eq_iff

/-- Relabelling by a permutation moves the predicate set along it. -/
@[simp]
theorem predSet_perm_smul (σ : Equiv.Perm V)
    (c : RelationalConfiguration unaryPredicateLanguage V) : (σ • c).predSet = σ '' c.predSet := by
  ext v
  rw [Set.mem_image_equiv, mem_predSet, mem_predSet, eval_perm_smul, predAtom_map]

/-- **Classification of codes of one unary predicate.** Two codes are isomorphic exactly when
their predicate sets have the same cardinality and so do the complements. -/
theorem isoSetoid_iff_mk_predSet {c d : RelationalConfiguration unaryPredicateLanguage V} :
    isoSetoid unaryPredicateLanguage V c d ↔
      #c.predSet = #d.predSet ∧ #(c.predSetᶜ : Set V) = #(d.predSetᶜ : Set V) := by
  rw [isoSetoid_iff_exists_perm_smul_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [predSet_perm_smul, ← σ.image_compl]
    exact ⟨(mk_image_eq σ.injective).symm, (mk_image_eq σ.injective).symm⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨e₁⟩ := Cardinal.eq.1 h₁
    obtain ⟨e₂⟩ := Cardinal.eq.1 h₂
    classical
    -- glue a bijection of the predicate sets and one of their complements
    refine ⟨Equiv.subtypeCongr e₁ e₂, predSet_injective ?_⟩
    ext v
    rw [predSet_perm_smul, Set.mem_image_equiv]
    obtain ⟨x, rfl⟩ := (Equiv.subtypeCongr e₁ e₂).surjective v
    rw [Equiv.symm_apply_apply]
    by_cases hx : x ∈ c.predSet
    · have hσ : Equiv.subtypeCongr e₁ e₂ x = e₁ ⟨x, hx⟩ := by simp [Equiv.subtypeCongr, hx]
      rw [hσ]
      exact iff_of_true hx (e₁ ⟨x, hx⟩).property
    · have hσ : Equiv.subtypeCongr e₁ e₂ x = e₂ ⟨x, hx⟩ := by simp [Equiv.subtypeCongr, hx]
      rw [hσ]
      exact iff_of_false hx (e₂ ⟨x, hx⟩).property

/-- **Bounded Scott height.** Every code of one unary predicate has Scott height at most `ω`. -/
theorem scottHeight_toStructure_le_omega0 (c : RelationalConfiguration unaryPredicateLanguage V) :
    @scottHeight unaryPredicateLanguage _ V c.toStructure ≤ ω :=
  @scottHeight_le_omega0_of_unary unaryPredicateLanguage _ _ V c.toStructure

variable [Countable V]

/-- **Classification on a countable carrier.** Two codes of one unary predicate on a countable
carrier are isomorphic exactly when their predicate sets have the same size in `ℕ∞`, and so do
the complements. -/
theorem isoSetoid_iff_encard_predSet {c d : RelationalConfiguration unaryPredicateLanguage V} :
    isoSetoid unaryPredicateLanguage V c d ↔
      c.predSet.encard = d.predSet.encard ∧ c.predSetᶜ.encard = d.predSetᶜ.encard := by
  simp only [isoSetoid_iff_mk_predSet, Set.encard, ← toENat_mk,
    toENat_eq_iff_of_le_aleph0 mk_le_aleph0 mk_le_aleph0]

/-- On a countable carrier, codes of one unary predicate have countably many isomorphism classes,
indexed by the sizes in `ℕ∞` of the predicate set and of its complement. -/
instance : Countable (Quotient (isoSetoid unaryPredicateLanguage V)) := by
  refine Function.Injective.countable (f := Quotient.lift
    (fun c => (c.predSet.encard, c.predSetᶜ.encard)) fun c d h =>
      Prod.ext_iff.2 (isoSetoid_iff_encard_predSet.1 h)) ?_
  rintro ⟨c⟩ ⟨d⟩ h
  exact Quotient.sound (isoSetoid_iff_encard_predSet.2 (Prod.ext_iff.1 h))

/-- **Isomorphism of codes of one unary predicate is smooth** on a countable carrier: it has
countably many classes, each Borel. -/
theorem isSmooth_isoSetoid_unaryPredicateLanguage :
    (isoSetoid unaryPredicateLanguage V).IsSmooth :=
  Setoid.isSmooth_of_countable_quotient measurableSet_setOf_isoSetoid_left

/-- Isomorphism of codes of one unary predicate on a countable carrier is Borel reducible to
`E₀`, through equality on Cantor space. -/
theorem borelReducible_isoSetoid_unaryPredicateLanguage_eZero :
    (isoSetoid unaryPredicateLanguage V).BorelReducible eZero :=
  (Setoid.isSmooth_def.1 isSmooth_isoSetoid_unaryPredicateLanguage).trans borelReducible_bot_eZero

/-- `E₀` is not Borel reducible to isomorphism of codes of one unary predicate on a countable
carrier, which is smooth. -/
theorem not_borelReducible_eZero_isoSetoid_unaryPredicateLanguage :
    ¬ eZero.BorelReducible (isoSetoid unaryPredicateLanguage V) :=
  fun h => not_isSmooth_of_borelReducible_eZero h isSmooth_isoSetoid_unaryPredicateLanguage

/-- Isomorphism on a Borel complete class is not Borel reducible to isomorphism of codes of one
unary predicate on a countable carrier: it would be smooth. -/
theorem not_borelReducible_classIso_isoSetoid_unaryPredicateLanguage {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)} (hK : BorelComplete K) :
    ¬ (classIso K).BorelReducible (isoSetoid unaryPredicateLanguage V) :=
  fun h => not_isSmooth_classIso_of_borelComplete hK
    (h.isSmooth isSmooth_isoSetoid_unaryPredicateLanguage)

/-- No class of codes of one unary predicate on `ℕ` is Borel complete. -/
theorem not_borelComplete_unaryPredicateLanguage
    (K : Set (RelationalConfiguration unaryPredicateLanguage ℕ)) : ¬ BorelComplete K :=
  fun hK => not_borelReducible_classIso_isoSetoid_unaryPredicateLanguage hK
    (Setoid.borelReducible_comap measurable_subtypeVal _)

end RelationalConfiguration

end TauCeti
