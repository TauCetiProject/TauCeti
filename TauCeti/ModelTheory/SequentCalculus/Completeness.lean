/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.ModelExistence.ModelExistence
public import TauCeti.ModelTheory.SequentCalculus.ConsistencyProperty
public import TauCeti.ModelTheory.SequentCalculus.LanguageMap
public import TauCeti.ModelTheory.SequentCalculus.Soundness
public import TauCeti.ModelTheory.Sublanguage

/-!
# Completeness of the cut-free sequent calculus

This file proves that the sequent calculus `LK` with equality is complete without cuts: every
valid sequent `Γ ⇒ Δ` of first-order formulas, over an arbitrary language, has a derivation of cut
rank `0` (`TauCeti.SequentCalculus.exists_cutRank_eq_zero_of_valid`). Together with soundness
(`TauCeti.SequentCalculus.LKDerivation.valid`), a sequent has a derivation exactly when it is
valid, and then it has a cut-free one: cut is admissible, which is proved here semantically and
in `TauCeti.ModelTheory.SequentCalculus.CutElimination` syntactically, with a bound on the height.
For a first-order theory `T` and a sentence `φ`, Mathlib's semantic consequence `T ⊨ᵇ φ` holds
exactly when `φ` has a cut-free derivation from finitely many axioms of `T`
(`TauCeti.SequentCalculus.models_iff_exists_cutRank_eq_zero`); this is Gödel's completeness
theorem for the calculus, combined with the compactness theorem of Mathlib.

The proof is semantic. For a language with countably many function and relation symbols, suppose
that `Γ ⇒ Δ` has no cut-free derivation. Moving the formulas of `Δ` to the antecedent as negations
(`TauCeti.SequentCalculus.LKDerivation.exists_image_not_inversion`), neither has `Γ, ¬Δ ⇒ ∅`, so
the Henkin sentences of `Γ, ¬Δ` form a member of the consistency property of unrefutable sets
(`TauCeti.SequentCalculus.unrefutableConsistencyProperty`). The model existence theorem gives a
nonempty structure in which they hold, and reading each free variable `c` as the interpretation
of the Henkin constant `c` gives an assignment that makes every formula of `Γ` true and every
formula of `Δ` false; so `Γ ⇒ Δ` is not valid.

A sequent mentions finitely many symbols. Over an arbitrary language it is the image of a sequent
of the countable symbol sublanguage of those symbols, which is valid because every nonempty
structure of the sublanguage expands to the whole language; the cut-free derivation of the
sublanguage sequent is then mapped along the inclusion
(`TauCeti.SequentCalculus.LKDerivation.exists_map`).

## Main results

* `TauCeti.SequentCalculus.exists_cutRank_eq_zero_of_valid`: every valid sequent has a derivation
  without cuts.
* `TauCeti.SequentCalculus.nonempty_lkDerivation_iff_valid`: a sequent has a derivation exactly
  when it is valid.
* `TauCeti.SequentCalculus.models_iff_exists_cutRank_eq_zero`: a theory entails a sentence
  exactly when finitely many of its axioms derive it without cuts.

## References

* Samuel R. Buss, *An introduction to proof theory*, in *Handbook of Proof Theory*, Elsevier,
  1998, Theorem 2.3.7 (completeness of the cut-free calculus, for sequents and for theories,
  for languages without equality).
* Jean H. Gallier, *Logic for Computer Science: Foundations of Automatic Theorem Proving*, second
  edition, Dover, 2015, Theorem 5.6.1 (completeness of the calculus with equality).
* R. M. Smullyan, *First-Order Logic*, Springer, 1968, Chapter VI: completeness of a cut-free
  analytic calculus from the model existence theorem for analytic consistency properties.
-/

public section

universe u v

open FirstOrder Language BoundedFormula

namespace TauCeti.SequentCalculus

variable {L : Language.{u, v}} {Γ Δ : Finset (L.Formula ℕ)}

open Classical in
/-- Completeness of the cut-free calculus for a language with countably many symbols, through the
model existence theorem for the consistency property of unrefutable sets. -/
private theorem exists_cutRank_eq_zero_of_valid_of_countable [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] (h : Valid Γ Δ) : ∃ d : LKDerivation Γ Δ, d.cutRank = 0 := by
  by_contra hd
  -- A cut-free refutation of `Γ, ¬Δ` would give a cut-free derivation of `Γ ⇒ Δ`.
  have hΘ : ¬∃ d : LKDerivation (Γ ∪ Δ.image BoundedFormula.not) ∅, d.cutRank = 0 := by
    rintro ⟨d, hd₀⟩
    obtain ⟨d, -, hc⟩ := LKDerivation.exists_image_not_inversion Δ d
    obtain ⟨d, -, hc'⟩ := d.exists_weaken (Γ' := Γ) (Δ' := Δ) subset_rfl (by simp)
    exact hd ⟨d, by omega⟩
  obtain ⟨M, _, -, -, hM, -⟩ := (unrefutableConsistencyProperty L).model_existence.{u, v, max u v}
    (image_toHenkin_mem_unrefutableConsistencyProperty_iff.2 hΘ)
    ((Finset.countable_toSet _).image _)
  let := (L.lhomWithConstants ℕ).reduct M
  -- Every formula of `Γ, ¬Δ` holds when each variable `c` is read as the constant `c`.
  have hv : ∀ φ ∈ Γ ∪ Δ.image BoundedFormula.not, φ.Realize fun c => (L.con c : M) := by
    intro φ hφ
    simpa [Formula.Realize] using hM.realize_of_mem (Set.mem_image_of_mem _ hφ)
  obtain ⟨ψ, hψ, hψv⟩ := valid_iff.1 h M _ fun φ hφ => hv φ (Finset.mem_union_left _ hφ)
  exact hv ψ.not (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ)) hψv

open Classical in
/-- A sequent of a symbol sublanguage is valid when its image in the whole language is: a
nonempty structure of the sublanguage expands to the whole language. -/
private theorem valid_of_valid_image_symbSublangIncl {F : Set (Σ n, L.Functions n)}
    {R : Set (Σ n, L.Relations n)} {Γ Δ : Finset ((symbSublang F R).Formula ℕ)}
    (h : Valid (Γ.image (symbSublangIncl F R).onFormula)
      (Δ.image (symbSublangIncl F R).onFormula)) : Valid Γ Δ := by
  refine valid_iff.2 fun M _ v hv => ?_
  have : Nonempty M := ⟨v 0⟩
  let : L.Structure M := expandSymbStructure F R M
  obtain ⟨ψ, hψ, hψv⟩ := valid_iff.1 h M v (by simpa [LHom.realize_onFormula] using hv)
  obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hψ
  exact ⟨χ, hχ, (LHom.realize_onFormula _ χ).1 hψv⟩

open Classical in
/-- **Completeness of the cut-free sequent calculus.** Every valid sequent `Γ ⇒ Δ` of first-order
formulas, over an arbitrary language, has a derivation without cuts in `LK`. -/
theorem exists_cutRank_eq_zero_of_valid (h : Valid Γ Δ) :
    ∃ d : LKDerivation Γ Δ, d.cutRank = 0 := by
  -- Restrict to the countable sublanguage of the symbols of `Γ ∪ Δ`.
  choose F₀ hF₀ R₀ hR₀ hrange₀ using fun φ : L.Formula ℕ =>
    φ.exists_finite_forall_mem_range_onBoundedFormula
  set F := ⋃ φ ∈ Γ ∪ Δ, F₀ φ
  set R := ⋃ φ ∈ Γ ∪ Δ, R₀ φ
  have : Countable F := ((Γ ∪ Δ).finite_toSet.biUnion fun φ _ => hF₀ φ).countable.to_subtype
  have : Countable R := ((Γ ∪ Δ).finite_toSet.biUnion fun φ _ => hR₀ φ).countable.to_subtype
  have hrange : ((Γ ∪ Δ : Finset _) : Set (L.Formula ℕ)) ⊆
      (symbSublangIncl F R).onFormula '' Set.univ := fun φ hφ =>
    let ⟨φ₀, hφ₀⟩ := hrange₀ φ F R (Set.subset_biUnion_of_mem (u := F₀) hφ)
      (Set.subset_biUnion_of_mem (u := R₀) hφ)
    ⟨φ₀, Set.mem_univ _, hφ₀⟩
  obtain ⟨Γ₀, -, hΓ₀⟩ := Finset.subset_set_image_iff.1
    ((Finset.coe_subset.2 Finset.subset_union_left).trans hrange)
  obtain ⟨Δ₀, -, hΔ₀⟩ := Finset.subset_set_image_iff.1
    ((Finset.coe_subset.2 Finset.subset_union_right).trans hrange)
  rw [← hΓ₀, ← hΔ₀] at h ⊢
  obtain ⟨d₀, hd₀⟩ := exists_cutRank_eq_zero_of_valid_of_countable
    (valid_of_valid_image_symbSublangIncl h)
  obtain ⟨d, -, hd⟩ := d₀.exists_map (symbSublangIncl F R)
  exact ⟨d, hd.trans hd₀⟩

/-- **Soundness and completeness of `LK`.** A sequent has a derivation exactly when it is
valid. -/
theorem nonempty_lkDerivation_iff_valid : Nonempty (LKDerivation Γ Δ) ↔ Valid Γ Δ :=
  ⟨fun ⟨d⟩ => d.valid, fun h => ⟨(exists_cutRank_eq_zero_of_valid h).choose⟩⟩

open Classical in
/-- **Completeness for theories.** A theory `T` entails a sentence `φ` exactly when some finite
`T₀ ⊆ T` derives `φ` without cuts, that is, the sequent `T₀ ⇒ φ`, with sentences read as formulas
without free variables, has a derivation of cut rank `0`. -/
theorem models_iff_exists_cutRank_eq_zero {T : L.Theory} {φ : L.Sentence} :
    T ⊨ᵇ φ ↔ ∃ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T ∧
      ∃ d : LKDerivation (T₀.image (Formula.relabel Empty.elim)) {φ.relabel Empty.elim},
        d.cutRank = 0 := by
  rw [Theory.models_iff_finset_models]
  refine exists_congr fun T₀ => and_congr_right fun _ => ⟨fun h => ?_, fun ⟨d, _⟩ => ?_⟩
  · refine exists_cutRank_eq_zero_of_valid (valid_iff.2 fun M _ v hv =>
      ⟨_, Finset.mem_singleton_self _, ?_⟩)
    have : Nonempty M := ⟨v 0⟩
    have : M ⊨ (T₀ : L.Theory) := Theory.model_iff _ |>.2 fun ψ hψ =>
      (Sentence.realize_relabel ψ v).1 (hv _ (Finset.mem_image_of_mem _ hψ))
    exact (Sentence.realize_relabel φ v).2 (h.realize_sentence M)
  · refine Theory.models_sentence_iff.2 fun M => ?_
    let v : ℕ → M := fun _ => Classical.arbitrary M
    obtain ⟨ψ, hψ, hψv⟩ := d.sound v fun χ hχ => by
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hχ
      exact (Sentence.realize_relabel θ v).2 (Theory.realize_sentence_of_mem _ hθ)
    rw [Finset.mem_singleton.1 hψ] at hψv
    exact (Sentence.realize_relabel φ v).1 hψv

end TauCeti.SequentCalculus
