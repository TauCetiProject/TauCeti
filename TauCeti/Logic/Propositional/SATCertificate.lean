/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.CNFCertificateVerifier
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Dedup

/-!
# SAT certificates

The verifier searches the certificate string to obtain a Boolean assignment. A satisfying
assignment yields a canonical certificate encoding its true variables as positive literals.
Such a certificate can be chosen no longer than the formula's binary code.
-/

public section

namespace TauCeti.Propositional

open Std.Sat

private def certificate (F : List (List (Literal ℕ))) (τ : ℕ → Bool) : List (Literal ℕ) :=
  ((F.flatten.filter fun l => τ l.1).map fun l => (l.1, true)).dedup

private theorem certificateAssignment_certificate {F : List (List (Literal ℕ))}
    (τ : ℕ → Bool) {D : List (Literal ℕ)} (hD : D ∈ F) {l : Literal ℕ} (hl : l ∈ D) :
    CertificateSearch.search (Computability.encodeNat l.1) (encodeClause (certificate F τ)) =
      τ l.1 := by
  have hmem : l ∈ F.flatten := List.mem_flatten.mpr ⟨D, hD, hl⟩
  rw [Bool.eq_iff_iff, CertificateSearch.search_encodeClause]
  simp only [certificate, List.mem_dedup, List.mem_map, List.mem_filter, Prod.mk.injEq, and_true]
  exact ⟨fun ⟨_, ⟨_, ht⟩, he⟩ => he ▸ ht, fun ht => ⟨l, ⟨hmem, ht⟩, rfl⟩⟩

private theorem length_encodeClause_le_of_sublist {C D : List (Literal ℕ)} (h : C.Sublist D) :
    (encodeClause C).length ≤ (encodeClause D).length := by
  rw [length_encodeClause, length_encodeClause]
  exact Nat.add_le_add_left ((h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)) _

private theorem length_encodeClause_flatten (F : List (List (Literal ℕ))) :
    (encodeClause F.flatten).length ≤ (encodeCNF F).length := by
  induction F with
  | nil => simp
  | cons C F ih =>
    simp only [encodeCNF_cons, List.length_cons, List.length_append, length_encodeClause,
      List.flatten_cons, List.map_append, List.sum_append] at ih ⊢
    omega

private theorem length_encodeClause_certificate (F : List (List (Literal ℕ))) (τ : ℕ → Bool) :
    (encodeClause (certificate F τ)).length ≤ (encodeCNF F).length := by
  let positive (l : Literal ℕ) : Literal ℕ := (l.1, true)
  have hsub : (certificate F τ).Sublist (F.flatten.map positive) :=
    (List.dedup_sublist _).trans (List.filter_sublist.map positive)
  refine (length_encodeClause_le_of_sublist hsub).trans ?_
  simpa only [length_encodeClause, List.map_map, Function.comp_def, positive] using
    length_encodeClause_flatten F

/-- SAT has sound and complete certificates with a linear length bound on the encoded input. -/
theorem mem_satLang_iff_exists_certificate (x : List Bool) :
    x ∈ satLang ↔ ∃ w, w.length ≤ x.length ∧
      CNFCertificateVerifier.checkPair (BitString.pair x w) = true := by
  simp only [mem_satLang_iff, satisfiable_iff, CNFCertificateVerifier.checkPair_eq_true_iff]
  constructor
  · rintro ⟨F, rfl, τ, hτ⟩
    refine ⟨encodeClause (certificate F τ), length_encodeClause_certificate F τ,
      F, _, rfl, models_cnfOfLists_iff.mpr ?_⟩
    intro D hD
    obtain ⟨l, hl, hlτ⟩ := models_cnfOfLists_iff.mp hτ D hD
    exact ⟨l, hl, (certificateAssignment_certificate τ hD hl).trans hlτ⟩
  · rintro ⟨w, -, F, u, heq, hu⟩
    exact ⟨F, (BitString.pair_injective2 heq).1.symm, _, hu⟩

end TauCeti.Propositional
