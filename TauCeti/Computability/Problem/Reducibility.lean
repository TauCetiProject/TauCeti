/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Basic
public import TauCeti.Computability.SingleOracle.Characteristic
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal

/-!
# Reducibilities between instance–solution problems

Reverse mathematics compares instance–solution problems `P` and `Q` by transforming each instance
of `P` into an instance of `Q` and transforming each solution of that `Q`-instance back into a
solution of the original `P`-instance. Depending on whether the transformations are uniform and
whether the backward transformation may also read the original instance, this yields four
effectiveness-based reducibilities, together with a fifth semantic reducibility via `ω`-models:

* `ComputableReducible P Q` (`P ≤_c Q`): non-uniform Turing reductions, with backward access to
  `X ⊕ Y'`;
* `StrongComputableReducible P Q` (`P ≤_sc Q`): non-uniform Turing reductions, with backward access
  to `Y'` alone;
* `WeihrauchReducible P Q` (`P ≤_W Q`): uniform single-oracle codes, with backward access to
  `X ⊕ Y'`;
* `StrongWeihrauchReducible P Q` (`P ≤_sW Q`): uniform single-oracle codes, with backward access to
  `Y'` alone;
* `OmegaModelReducible P Q` (`P ≤_ω Q`): every Turing ideal modelling `Q` also models `P`.

Uniform reductions are stated via `TauCeti.Oracle.Single.ComputesCharFun` from
`TauCeti.Computability.SingleOracle.Characteristic`. The file proves that all five relations are
preorders with the expected implications `≤_sW → ≤_W → ≤_c → ≤_ω` and `≤_sW → ≤_sc → ≤_c` (and the
corresponding implications on equivalences), provides mixed `Trans` instances across distinct
reducibilities and between each equivalence and its reducibility, characterizes `Problem.id` and
`Problem.tj` via the complexity predicates of `TauCeti.Computability.Problem.Basic`, records that
`≤_ω` preserves totality downward while `≤_c`
preserves admitting computable solutions, low solutions, and cone avoidance downward and coding the
jump upward (via `ComputableReducible.exists_instance_of_turingReducible`), and establishes
`Problem.id ≤_sW Problem.tj` and `¬Problem.tj ≤_ω Problem.id`.

## Main definitions

* `TauCeti.ReverseMathematics.ComputableReducible` (`≤_c`),
  `TauCeti.ReverseMathematics.StrongComputableReducible` (`≤_sc`),
  `TauCeti.ReverseMathematics.WeihrauchReducible` (`≤_W`),
  `TauCeti.ReverseMathematics.StrongWeihrauchReducible` (`≤_sW`),
  `TauCeti.ReverseMathematics.OmegaModelReducible` (`≤_ω`): the five problem reducibilities.
* `TauCeti.ReverseMathematics.ComputableEquivalent` (`≡_c`),
  `TauCeti.ReverseMathematics.StrongComputableEquivalent` (`≡_sc`),
  `TauCeti.ReverseMathematics.WeihrauchEquivalent` (`≡_W`),
  `TauCeti.ReverseMathematics.StrongWeihrauchEquivalent` (`≡_sW`),
  `TauCeti.ReverseMathematics.OmegaModelEquivalent` (`≡_ω`): the induced equivalences.

## Main results

* `IsPreorder` instances for all five reducibilities, and mixed `Trans` instances for every
  ordered pair of distinct reducibilities and for each equivalence with its reducibility.
* `StrongWeihrauchReducible.of_subset`,
  `Problem.of_strongWeihrauchReducible_of_subset`: identity-program strong Weihrauch reductions
  from restricting instances and enlarging solution sets.
* `StrongWeihrauchReducible.weihrauchReducible`,
  `StrongWeihrauchReducible.strongComputableReducible`,
  `WeihrauchReducible.computableReducible`,
  `StrongComputableReducible.computableReducible`,
  `ComputableReducible.omegaModelReducible`, and the corresponding implications on equivalences:
  the hierarchy implications.
* `admitsComputableSolutions_iff_computableReducible_id`,
  `id_computableReducible_iff`,
  `weihrauchReducible_id_iff`,
  `codesJump_iff_tj_computableReducible`: characterizations of `Problem.id` and `Problem.tj`.
* `OmegaModelReducible.isTotal`,
  `ComputableReducible.admitsComputableSolutions`,
  `ComputableReducible.exists_instance_of_turingReducible`,
  `ComputableReducible.codesJump`,
  `ComputableReducible.admitsLowSolutions`,
  `ComputableReducible.admitsConeAvoidance`: preservation of totality and complexity predicates.
* `Problem.AdmitsConeAvoidance.not_tj_omegaModelReducible`,
  `Problem.AdmitsConeAvoidance.not_tj_computableReducible`: nonreducibility of `Problem.tj` for
  any problem admitting cone avoidance.
* `id_strongWeihrauchReducible_tj`, `not_tj_omegaModelReducible_id`: strict separation of
  `Problem.id` and `Problem.tj`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 4.2, 4.3, 4.4 and 4.6.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-! ### The five reducibilities and their equivalences -/

/-- **Computable reducibility** `P ≤_c Q`: every instance `X` of `P` computes an instance `X'` of
`Q` such that every solution `Y'` to `X'` computes, together with `X`, a solution to `X`. -/
def ComputableReducible (P Q : Problem) : Prop :=
  ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, TuringReducible X'.oracle X.oracle ∧
    ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, TuringReducible Y.oracle (X.join Y').oracle

/-- Unfolding characterization of `ComputableReducible`. -/
theorem computableReducible_iff {P Q : Problem} :
    ComputableReducible P Q ↔
      ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, TuringReducible X'.oracle X.oracle ∧
        ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X,
          TuringReducible Y.oracle (X.join Y').oracle :=
  Iff.rfl

/-- **Strong computable reducibility** `P ≤_sc Q`: every instance `X` of `P` computes an instance
`X'` of `Q` such that every solution `Y'` to `X'` computes, without `X`, a solution to `X`. -/
def StrongComputableReducible (P Q : Problem) : Prop :=
  ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, TuringReducible X'.oracle X.oracle ∧
    ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, TuringReducible Y.oracle Y'.oracle

/-- Unfolding characterization of `StrongComputableReducible`. -/
theorem strongComputableReducible_iff {P Q : Problem} :
    StrongComputableReducible P Q ↔
      ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, TuringReducible X'.oracle X.oracle ∧
        ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, TuringReducible Y.oracle Y'.oracle :=
  Iff.rfl

/-- **Weihrauch reducibility** `P ≤_W Q`: uniform single-oracle programs `Φ` and `Ψ` map each
`P`-instance `X` to a `Q`-instance `X'`, and each `Q`-solution `Y'` to `X'` together with `X` to
a `P`-solution to `X`. -/
def WeihrauchReducible (P Q : Problem) : Prop :=
  ∃ Φ Ψ : Code, ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, ComputesCharFun X.oracle Φ X' ∧
    ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, ComputesCharFun (X.join Y').oracle Ψ Y

/-- Unfolding characterization of `WeihrauchReducible`. -/
theorem weihrauchReducible_iff {P Q : Problem} :
    WeihrauchReducible P Q ↔
      ∃ Φ Ψ : Code, ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, ComputesCharFun X.oracle Φ X' ∧
        ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, ComputesCharFun (X.join Y').oracle Ψ Y :=
  Iff.rfl

/-- **Strong Weihrauch reducibility** `P ≤_sW Q`: uniform single-oracle programs `Φ` and `Ψ` map
each `P`-instance `X` to a `Q`-instance `X'`, and each `Q`-solution `Y'` to `X'` alone to a
`P`-solution to `X`. -/
def StrongWeihrauchReducible (P Q : Problem) : Prop :=
  ∃ Φ Ψ : Code, ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, ComputesCharFun X.oracle Φ X' ∧
    ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, ComputesCharFun Y'.oracle Ψ Y

/-- Unfolding characterization of `StrongWeihrauchReducible`. -/
theorem strongWeihrauchReducible_iff {P Q : Problem} :
    StrongWeihrauchReducible P Q ↔
      ∃ Φ Ψ : Code, ∀ X ∈ P.instances, ∃ X' ∈ Q.instances, ComputesCharFun X.oracle Φ X' ∧
        ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X, ComputesCharFun Y'.oracle Ψ Y :=
  Iff.rfl

/-- **`ω`-model reducibility** `P ≤_ω Q`: every Turing ideal satisfying `Q` satisfies `P`. -/
def OmegaModelReducible (P Q : Problem) : Prop :=
  ∀ S : Set (Set ℕ), IsTuringIdeal S → ModelsProblem S Q → ModelsProblem S P

/-- Unfolding characterization of `OmegaModelReducible`. -/
theorem omegaModelReducible_iff {P Q : Problem} :
    OmegaModelReducible P Q ↔
      ∀ S : Set (Set ℕ), IsTuringIdeal S → ModelsProblem S Q → ModelsProblem S P :=
  Iff.rfl

/-- **Computable equivalence** `P ≡_c Q`. -/
abbrev ComputableEquivalent (P Q : Problem) : Prop :=
  AntisymmRel ComputableReducible P Q

/-- **Strong computable equivalence** `P ≡_sc Q`. -/
abbrev StrongComputableEquivalent (P Q : Problem) : Prop :=
  AntisymmRel StrongComputableReducible P Q

/-- **Weihrauch equivalence** `P ≡_W Q`. -/
abbrev WeihrauchEquivalent (P Q : Problem) : Prop :=
  AntisymmRel WeihrauchReducible P Q

/-- **Strong Weihrauch equivalence** `P ≡_sW Q`. -/
abbrev StrongWeihrauchEquivalent (P Q : Problem) : Prop :=
  AntisymmRel StrongWeihrauchReducible P Q

/-- **`ω`-model equivalence** `P ≡_ω Q`. -/
abbrev OmegaModelEquivalent (P Q : Problem) : Prop :=
  AntisymmRel OmegaModelReducible P Q

@[inherit_doc] scoped infix:50 " ≤_c " => ComputableReducible
@[inherit_doc] scoped infix:50 " ≡_c " => ComputableEquivalent
@[inherit_doc] scoped infix:50 " ≤_sc " => StrongComputableReducible
@[inherit_doc] scoped infix:50 " ≡_sc " => StrongComputableEquivalent
@[inherit_doc] scoped infix:50 " ≤_W " => WeihrauchReducible
@[inherit_doc] scoped infix:50 " ≡_W " => WeihrauchEquivalent
@[inherit_doc] scoped infix:50 " ≤_sW " => StrongWeihrauchReducible
@[inherit_doc] scoped infix:50 " ≡_sW " => StrongWeihrauchEquivalent
@[inherit_doc] scoped infix:50 " ≤_ω " => OmegaModelReducible
@[inherit_doc] scoped infix:50 " ≡_ω " => OmegaModelEquivalent

/-! ### Preorder laws -/

@[refl, simp]
protected theorem ComputableReducible.refl (P : Problem) : P ≤_c P :=
  fun X hX => ⟨X, hX, TuringReducible.refl _, fun Y hY => ⟨Y, hY, Set.turingReducible_join_right⟩⟩

protected theorem ComputableReducible.rfl {P : Problem} : P ≤_c P :=
  .refl P

@[trans]
theorem ComputableReducible.trans {P Q R : Problem} (hPQ : P ≤_c Q) (hQR : Q ≤_c R) :
    P ≤_c R := by
  intro X hX
  obtain ⟨X₁, hX₁, hX₁X, hback₁⟩ := hPQ X hX
  obtain ⟨X₂, hX₂, hX₂X₁, hback₂⟩ := hQR X₁ hX₁
  refine ⟨X₂, hX₂, hX₂X₁.trans hX₁X, fun Y₂ hY₂ => ?_⟩
  obtain ⟨Y₁, hY₁, hY₁red⟩ := hback₂ Y₂ hY₂
  obtain ⟨Y, hY, hYred⟩ := hback₁ Y₁ hY₁
  refine ⟨Y, hY, hYred.trans (Set.join_turingReducible Set.turingReducible_join_left ?_)⟩
  exact hY₁red.trans (Set.join_turingReducible
    (hX₁X.trans Set.turingReducible_join_left) Set.turingReducible_join_right)

instance : IsPreorder Problem ComputableReducible where
  refl := .refl
  trans _ _ _ := ComputableReducible.trans

@[refl, simp]
protected theorem StrongComputableReducible.refl (P : Problem) : P ≤_sc P :=
  fun X hX => ⟨X, hX, TuringReducible.refl _, fun Y hY => ⟨Y, hY, TuringReducible.refl _⟩⟩

protected theorem StrongComputableReducible.rfl {P : Problem} : P ≤_sc P :=
  .refl P

@[trans]
theorem StrongComputableReducible.trans {P Q R : Problem} (hPQ : P ≤_sc Q) (hQR : Q ≤_sc R) :
    P ≤_sc R := by
  intro X hX
  obtain ⟨X₁, hX₁, hX₁X, hback₁⟩ := hPQ X hX
  obtain ⟨X₂, hX₂, hX₂X₁, hback₂⟩ := hQR X₁ hX₁
  refine ⟨X₂, hX₂, hX₂X₁.trans hX₁X, fun Y₂ hY₂ => ?_⟩
  obtain ⟨Y₁, hY₁, hY₁red⟩ := hback₂ Y₂ hY₂
  obtain ⟨Y, hY, hYred⟩ := hback₁ Y₁ hY₁
  exact ⟨Y, hY, hYred.trans hY₁red⟩

instance : IsPreorder Problem StrongComputableReducible where
  refl := .refl
  trans _ _ _ := StrongComputableReducible.trans

@[refl, simp]
protected theorem WeihrauchReducible.refl (P : Problem) : P ≤_W P := by
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  exact ⟨.oracle, cR, fun X hX =>
    ⟨X, hX, computesCharFun_oracle X, fun Y hY => ⟨Y, hY, hcR X Y⟩⟩⟩

protected theorem WeihrauchReducible.rfl {P : Problem} : P ≤_W P :=
  .refl P

@[trans]
theorem WeihrauchReducible.trans {P Q R : Problem} (hPQ : P ≤_W Q) (hQR : Q ≤_W R) :
    P ≤_W R := by
  obtain ⟨Φ₁, Ψ₁, h₁⟩ := hPQ
  obtain ⟨Φ₂, Ψ₂, h₂⟩ := hQR
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  refine ⟨Φ₂.subst Φ₁, Ψ₁.subst (j cL (Ψ₂.subst (j (Φ₁.subst cL) cR))), fun X hX => ?_⟩
  obtain ⟨X₁, hX₁, hΦ₁, hback₁⟩ := h₁ X hX
  obtain ⟨X₂, hX₂, hΦ₂, hback₂⟩ := h₂ X₁ hX₁
  refine ⟨X₂, hX₂, hΦ₁.subst hΦ₂, fun Y₂ hY₂ => ?_⟩
  obtain ⟨Y₁, hY₁, hΨ₂⟩ := hback₂ Y₂ hY₂
  obtain ⟨Y, hY, hΨ₁⟩ := hback₁ Y₁ hY₁
  have hjoin₁ : ComputesCharFun (X.join Y₂).oracle (j (Φ₁.subst cL) cR) (X₁.join Y₂) :=
    hj _ _ _ _ _ ((hcL X Y₂).subst hΦ₁) (hcR X Y₂)
  exact ⟨Y, hY, (hj _ _ _ _ _ (hcL X Y₂) (hjoin₁.subst hΨ₂)).subst hΨ₁⟩

instance : IsPreorder Problem WeihrauchReducible where
  refl := .refl
  trans _ _ _ := WeihrauchReducible.trans

@[refl, simp]
protected theorem StrongWeihrauchReducible.refl (P : Problem) : P ≤_sW P :=
  ⟨.oracle, .oracle, fun X hX =>
    ⟨X, hX, computesCharFun_oracle X, fun Y hY => ⟨Y, hY, computesCharFun_oracle Y⟩⟩⟩

protected theorem StrongWeihrauchReducible.rfl {P : Problem} : P ≤_sW P :=
  .refl P

@[trans]
theorem StrongWeihrauchReducible.trans {P Q R : Problem} (hPQ : P ≤_sW Q) (hQR : Q ≤_sW R) :
    P ≤_sW R := by
  obtain ⟨Φ₁, Ψ₁, h₁⟩ := hPQ
  obtain ⟨Φ₂, Ψ₂, h₂⟩ := hQR
  refine ⟨Φ₂.subst Φ₁, Ψ₁.subst Ψ₂, fun X hX => ?_⟩
  obtain ⟨X₁, hX₁, hΦ₁, hback₁⟩ := h₁ X hX
  obtain ⟨X₂, hX₂, hΦ₂, hback₂⟩ := h₂ X₁ hX₁
  refine ⟨X₂, hX₂, hΦ₁.subst hΦ₂, fun Y₂ hY₂ => ?_⟩
  obtain ⟨Y₁, hY₁, hΨ₂⟩ := hback₂ Y₂ hY₂
  obtain ⟨Y, hY, hΨ₁⟩ := hback₁ Y₁ hY₁
  exact ⟨Y, hY, hΨ₂.subst hΨ₁⟩

instance : IsPreorder Problem StrongWeihrauchReducible where
  refl := .refl
  trans _ _ _ := StrongWeihrauchReducible.trans

/-- If every instance of `P` is an instance of `Q` and every `Q`-solution to a `P`-instance is
also a `P`-solution, then `P ≤_sW Q` via the identity programs. -/
theorem StrongWeihrauchReducible.of_subset {P Q : Problem}
    (hI : P.instances ⊆ Q.instances)
    (hS : ∀ X ∈ P.instances, Q.solutions X ⊆ P.solutions X) : P ≤_sW Q :=
  ⟨.oracle, .oracle, fun X hX =>
    ⟨X, hI hX, computesCharFun_oracle X, fun Y hY =>
      ⟨Y, hS X hX hY, computesCharFun_oracle Y⟩⟩⟩

/-- Restricting the instance set of `Problem.of` yields a strong Weihrauch reduction
`Problem.of I s ≤_sW Problem.of J s`. -/
theorem Problem.of_strongWeihrauchReducible_of_subset {I J : Set (Set ℕ)}
    {s : Set ℕ → Set (Set ℕ)} (h : I ⊆ J) :
    Problem.of I s ≤_sW Problem.of J s :=
  StrongWeihrauchReducible.of_subset (by simpa using h) fun _ hX _ hY =>
    Problem.mem_solutions_of.2 ⟨by simpa using hX, (Problem.mem_solutions_of.1 hY).2⟩

@[refl, simp]
protected theorem OmegaModelReducible.refl (P : Problem) : P ≤_ω P :=
  fun _ _ h => h

protected theorem OmegaModelReducible.rfl {P : Problem} : P ≤_ω P :=
  .refl P

@[trans]
theorem OmegaModelReducible.trans {P Q R : Problem} (hPQ : P ≤_ω Q) (hQR : Q ≤_ω R) :
    P ≤_ω R :=
  fun S hS hR => hPQ S hS (hQR S hS hR)

instance : IsPreorder Problem OmegaModelReducible where
  refl := .refl
  trans _ _ _ := OmegaModelReducible.trans

/-! ### Implications between reducibilities and equivalences -/

/-- Strong Weihrauch reducibility implies Weihrauch reducibility. -/
theorem StrongWeihrauchReducible.weihrauchReducible {P Q : Problem} (h : P ≤_sW Q) : P ≤_W Q := by
  obtain ⟨Φ, Ψ, hPQ⟩ := h
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  refine ⟨Φ, Ψ.subst cR, fun X hX => ?_⟩
  obtain ⟨X', hX', hΦ, hback⟩ := hPQ X hX
  exact ⟨X', hX', hΦ, fun Y' hY' =>
    let ⟨Y, hY, hΨ⟩ := hback Y' hY'
    ⟨Y, hY, (hcR X Y').subst hΨ⟩⟩

/-- Strong Weihrauch reducibility implies strong computable reducibility. -/
theorem StrongWeihrauchReducible.strongComputableReducible {P Q : Problem} (h : P ≤_sW Q) :
    P ≤_sc Q := by
  obtain ⟨Φ, Ψ, hPQ⟩ := h
  intro X hX
  obtain ⟨X', hX', hΦ, hback⟩ := hPQ X hX
  exact ⟨X', hX', hΦ.turingReducible, fun Y' hY' =>
    let ⟨Y, hY, hΨ⟩ := hback Y' hY'
    ⟨Y, hY, hΨ.turingReducible⟩⟩

/-- Weihrauch reducibility implies computable reducibility. -/
theorem WeihrauchReducible.computableReducible {P Q : Problem} (h : P ≤_W Q) : P ≤_c Q := by
  obtain ⟨Φ, Ψ, hPQ⟩ := h
  intro X hX
  obtain ⟨X', hX', hΦ, hback⟩ := hPQ X hX
  exact ⟨X', hX', hΦ.turingReducible, fun Y' hY' =>
    let ⟨Y, hY, hΨ⟩ := hback Y' hY'
    ⟨Y, hY, hΨ.turingReducible⟩⟩

/-- Strong computable reducibility implies computable reducibility. -/
theorem StrongComputableReducible.computableReducible {P Q : Problem} (h : P ≤_sc Q) : P ≤_c Q := by
  intro X hX
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  exact ⟨X', hX', hX'X, fun Y' hY' =>
    let ⟨Y, hY, hYred⟩ := hback Y' hY'
    ⟨Y, hY, hYred.trans Set.turingReducible_join_right⟩⟩

/-- Computable reducibility implies `ω`-model reducibility. -/
theorem ComputableReducible.omegaModelReducible {P Q : Problem} (h : P ≤_c Q) : P ≤_ω Q := by
  intro S hS hQ
  rw [modelsProblem_iff] at hQ ⊢
  intro X hX hXS
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  obtain ⟨Y', hY', hY'S⟩ := hQ X' hX' (hS.mem_of_turingReducible hXS hX'X)
  obtain ⟨Y, hY, hYred⟩ := hback Y' hY'
  exact ⟨Y, hY, hS.mem_of_turingReducible_join hXS hY'S hYred⟩

/-- Strong Weihrauch equivalence implies Weihrauch equivalence. -/
theorem StrongWeihrauchEquivalent.weihrauchEquivalent {P Q : Problem} (h : P ≡_sW Q) : P ≡_W Q :=
  ⟨h.1.weihrauchReducible, h.2.weihrauchReducible⟩

/-- Strong Weihrauch equivalence implies strong computable equivalence. -/
theorem StrongWeihrauchEquivalent.strongComputableEquivalent {P Q : Problem} (h : P ≡_sW Q) :
    P ≡_sc Q :=
  ⟨h.1.strongComputableReducible, h.2.strongComputableReducible⟩

/-- Weihrauch equivalence implies computable equivalence. -/
theorem WeihrauchEquivalent.computableEquivalent {P Q : Problem} (h : P ≡_W Q) : P ≡_c Q :=
  ⟨h.1.computableReducible, h.2.computableReducible⟩

/-- Strong computable equivalence implies computable equivalence. -/
theorem StrongComputableEquivalent.computableEquivalent {P Q : Problem} (h : P ≡_sc Q) : P ≡_c Q :=
  ⟨h.1.computableReducible, h.2.computableReducible⟩

/-- Computable equivalence implies `ω`-model equivalence. -/
theorem ComputableEquivalent.omegaModelEquivalent {P Q : Problem} (h : P ≡_c Q) : P ≡_ω Q :=
  ⟨h.1.omegaModelReducible, h.2.omegaModelReducible⟩

/-! ### Mixed transitivity instances -/

instance : Trans StrongWeihrauchReducible WeihrauchReducible WeihrauchReducible where
  trans h₁ h₂ := h₁.weihrauchReducible.trans h₂

instance : Trans WeihrauchReducible StrongWeihrauchReducible WeihrauchReducible where
  trans h₁ h₂ := h₁.trans h₂.weihrauchReducible

instance : Trans StrongWeihrauchReducible StrongComputableReducible StrongComputableReducible where
  trans h₁ h₂ := h₁.strongComputableReducible.trans h₂

instance : Trans StrongComputableReducible StrongWeihrauchReducible StrongComputableReducible where
  trans h₁ h₂ := h₁.trans h₂.strongComputableReducible

instance : Trans StrongWeihrauchReducible ComputableReducible ComputableReducible where
  trans h₁ h₂ := h₁.weihrauchReducible.computableReducible.trans h₂

instance : Trans ComputableReducible StrongWeihrauchReducible ComputableReducible where
  trans h₁ h₂ := h₁.trans h₂.weihrauchReducible.computableReducible

instance : Trans StrongWeihrauchReducible OmegaModelReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.weihrauchReducible.computableReducible.omegaModelReducible.trans h₂

instance : Trans OmegaModelReducible StrongWeihrauchReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.trans h₂.weihrauchReducible.computableReducible.omegaModelReducible

instance : Trans WeihrauchReducible StrongComputableReducible ComputableReducible where
  trans h₁ h₂ := h₁.computableReducible.trans h₂.computableReducible

instance : Trans StrongComputableReducible WeihrauchReducible ComputableReducible where
  trans h₁ h₂ := h₁.computableReducible.trans h₂.computableReducible

instance : Trans WeihrauchReducible ComputableReducible ComputableReducible where
  trans h₁ h₂ := h₁.computableReducible.trans h₂

instance : Trans ComputableReducible WeihrauchReducible ComputableReducible where
  trans h₁ h₂ := h₁.trans h₂.computableReducible

instance : Trans WeihrauchReducible OmegaModelReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.computableReducible.omegaModelReducible.trans h₂

instance : Trans OmegaModelReducible WeihrauchReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.trans h₂.computableReducible.omegaModelReducible

instance : Trans StrongComputableReducible ComputableReducible ComputableReducible where
  trans h₁ h₂ := h₁.computableReducible.trans h₂

instance : Trans ComputableReducible StrongComputableReducible ComputableReducible where
  trans h₁ h₂ := h₁.trans h₂.computableReducible

instance : Trans StrongComputableReducible OmegaModelReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.computableReducible.omegaModelReducible.trans h₂

instance : Trans OmegaModelReducible StrongComputableReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.trans h₂.computableReducible.omegaModelReducible

instance : Trans ComputableReducible OmegaModelReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.omegaModelReducible.trans h₂

instance : Trans OmegaModelReducible ComputableReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.trans h₂.omegaModelReducible

instance :
    Trans StrongWeihrauchEquivalent StrongWeihrauchReducible StrongWeihrauchReducible where
  trans h₁ h₂ := h₁.1.trans h₂

instance :
    Trans StrongWeihrauchReducible StrongWeihrauchEquivalent StrongWeihrauchReducible where
  trans h₁ h₂ := h₁.trans h₂.1

instance : Trans WeihrauchEquivalent WeihrauchReducible WeihrauchReducible where
  trans h₁ h₂ := h₁.1.trans h₂

instance : Trans WeihrauchReducible WeihrauchEquivalent WeihrauchReducible where
  trans h₁ h₂ := h₁.trans h₂.1

instance :
    Trans StrongComputableEquivalent StrongComputableReducible StrongComputableReducible where
  trans h₁ h₂ := h₁.1.trans h₂

instance :
    Trans StrongComputableReducible StrongComputableEquivalent StrongComputableReducible where
  trans h₁ h₂ := h₁.trans h₂.1

instance : Trans ComputableEquivalent ComputableReducible ComputableReducible where
  trans h₁ h₂ := h₁.1.trans h₂

instance : Trans ComputableReducible ComputableEquivalent ComputableReducible where
  trans h₁ h₂ := h₁.trans h₂.1

instance : Trans OmegaModelEquivalent OmegaModelReducible OmegaModelReducible where
  trans h₁ h₂ := h₁.1.trans h₂

instance : Trans OmegaModelReducible OmegaModelEquivalent OmegaModelReducible where
  trans h₁ h₂ := h₁.trans h₂.1

/-! ### Preservation of totality and complexity predicates -/

/-- `ω`-model reducibility preserves totality downward. -/
theorem OmegaModelReducible.isTotal {P Q : Problem} (h : P ≤_ω Q) (hQ : Q.IsTotal) : P.IsTotal :=
  modelsProblem_univ_iff.1 (h Set.univ isTuringIdeal_univ (modelsProblem_univ_iff.2 hQ))

/-- Computable reducibility preserves admitting computable solutions downward. -/
theorem ComputableReducible.admitsComputableSolutions {P Q : Problem} (h : P ≤_c Q)
    (hQ : Q.AdmitsComputableSolutions) : P.AdmitsComputableSolutions := by
  rw [Problem.admitsComputableSolutions_iff] at hQ ⊢
  intro X hX
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  obtain ⟨Y', hY', hY'X'⟩ := hQ X' hX'
  obtain ⟨Y, hY, hYred⟩ := hback Y' hY'
  exact ⟨Y, hY, hYred.trans (Set.join_turingReducible (TuringReducible.refl _) (hY'X'.trans hX'X))⟩

/-- Relativized solution transport under computable reducibility: if `P ≤_c Q` and `X` is an
`A`-computable `P`-instance, then there is an `A`-computable `Q`-instance `X'` such that every
solution `Y'` to `X'` yields a solution `Y` to `X` with `Y ⊕ A ≤_T Y' ⊕ A`. -/
theorem ComputableReducible.exists_instance_of_turingReducible {P Q : Problem} (h : P ≤_c Q)
    {A X : Set ℕ} (hX : X ∈ P.instances) (hXA : TuringReducible X.oracle A.oracle) :
    ∃ X' ∈ Q.instances, TuringReducible X'.oracle A.oracle ∧
      ∀ Y' ∈ Q.solutions X', ∃ Y ∈ P.solutions X,
        TuringReducible (Y.join A).oracle (Y'.join A).oracle := by
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  refine ⟨X', hX', hX'X.trans hXA, fun Y' hY' => ?_⟩
  obtain ⟨Y, hY, hYred⟩ := hback Y' hY'
  exact ⟨Y, hY, Set.join_turingReducible
    (hYred.trans (Set.join_turingReducible
      (hXA.trans Set.turingReducible_join_right) Set.turingReducible_join_left))
    Set.turingReducible_join_right⟩

/-- Computable reducibility preserves coding the jump upward. -/
theorem ComputableReducible.codesJump {P Q : Problem} (h : P ≤_c Q) (hP : P.CodesJump) :
    Q.CodesJump := by
  rw [Problem.codesJump_iff] at hP ⊢
  intro A
  obtain ⟨X, hX, hXA, hsol⟩ := hP A
  obtain ⟨X', hX', hX'A, hback⟩ := h.exists_instance_of_turingReducible hX hXA
  refine ⟨X', hX', hX'A, fun Y' hY' => ?_⟩
  obtain ⟨Y, hY, hYA⟩ := hback Y' hY'
  exact (hsol Y hY).trans hYA

/-- Computable reducibility preserves admitting low solutions downward. -/
theorem ComputableReducible.admitsLowSolutions {P Q : Problem} (h : P ≤_c Q)
    (hQ : Q.AdmitsLowSolutions) : P.AdmitsLowSolutions := by
  rw [Problem.admitsLowSolutions_iff] at hQ ⊢
  intro A X hX hXA
  obtain ⟨X', hX', hX'A, hback⟩ := h.exists_instance_of_turingReducible hX hXA
  obtain ⟨Y', hY', hY'low⟩ := hQ A X' hX' hX'A
  obtain ⟨Y, hY, hYA⟩ := hback Y' hY'
  exact ⟨Y, hY, (Set.turingReducible_jump_jump hYA).trans hY'low⟩

/-- Computable reducibility preserves admitting cone avoidance downward. -/
theorem ComputableReducible.admitsConeAvoidance {P Q : Problem} (h : P ≤_c Q)
    (hQ : Q.AdmitsConeAvoidance) : P.AdmitsConeAvoidance := by
  rw [Problem.admitsConeAvoidance_iff] at hQ ⊢
  intro A C X hCA hX hXA
  obtain ⟨X', hX', hX'A, hback⟩ := h.exists_instance_of_turingReducible hX hXA
  obtain ⟨Y', hY', hY'avoid⟩ := hQ A C X' hCA hX' hX'A
  obtain ⟨Y, hY, hYA⟩ := hback Y' hY'
  exact ⟨Y, hY, fun hC => hY'avoid (hC.trans hYA)⟩

/-- The Turing jump problem does not `ω`-model reduce to a problem admitting cone avoidance. -/
theorem Problem.AdmitsConeAvoidance.not_tj_omegaModelReducible
    {P : Problem} (hP : P.AdmitsConeAvoidance) : ¬ Problem.tj ≤_ω P := by
  intro h
  obtain ⟨S, hS, -, -, hnot, hmod⟩ :=
    hP.exists_isTuringIdeal_modelsProblem_notMem (Set.not_jump_turingReducible ∅)
  exact hnot (modelsProblem_tj_iff.1 (omegaModelReducible_iff.1 h S hS hmod) ∅ hS.empty_mem)

/-- The Turing jump problem does not computably reduce to a problem admitting cone avoidance. -/
theorem Problem.AdmitsConeAvoidance.not_tj_computableReducible
    {P : Problem} (hP : P.AdmitsConeAvoidance) : ¬ Problem.tj ≤_c P :=
  fun h => hP.not_tj_omegaModelReducible h.omegaModelReducible

/-! ### Universal characterizations and separation of `Problem.id` and `Problem.tj` -/

/-- A problem admits computable solutions exactly when it computably reduces to `Problem.id`. -/
theorem admitsComputableSolutions_iff_computableReducible_id {P : Problem} :
    P.AdmitsComputableSolutions ↔ P ≤_c Problem.id := by
  constructor
  · intro h X hX
    obtain ⟨Y, hY, hYX⟩ := Problem.admitsComputableSolutions_iff.1 h X hX
    exact ⟨X, by simp, TuringReducible.refl _, fun Y' hY' =>
      ⟨Y, hY, hYX.trans (by
        rw [Problem.mem_solutions_id.1 hY']
        exact Set.turingReducible_join_left)⟩⟩
  · intro h
    exact h.admitsComputableSolutions Problem.id_admitsComputableSolutions

/-- `Problem.id` computably reduces to `P` exactly when `P` has a computable instance. -/
theorem id_computableReducible_iff {P : Problem} :
    Problem.id ≤_c P ↔ ∃ X ∈ P.instances, ComputablePred (· ∈ X) := by
  constructor
  · intro h
    obtain ⟨X, hX, hX₀, -⟩ := h ∅ (by simp)
    exact ⟨X, hX, (Set.turingReducible_empty_iff X).1 hX₀⟩
  · rintro ⟨X₀, hX₀, hcomp⟩ X _
    exact ⟨X₀, hX₀, hcomp.oracle_turingReducible X.oracle,
      fun _ _ => ⟨X, Problem.mem_solutions_id.2 rfl, Set.turingReducible_join_left⟩⟩

/-- A problem Weihrauch-reduces to `Problem.id` exactly when a single program computes a solution
from every instance. -/
theorem weihrauchReducible_id_iff {P : Problem} :
    P ≤_W Problem.id ↔
      ∃ Ψ : Code, ∀ X ∈ P.instances, ∃ Y ∈ P.solutions X, ComputesCharFun X.oracle Ψ Y := by
  constructor
  · rintro ⟨Φ, Ψ, h⟩
    obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
    refine ⟨Ψ.subst (j .oracle Φ), fun X hX => ?_⟩
    obtain ⟨X', _, hΦ, hback⟩ := h X hX
    obtain ⟨Y, hY, hΨ⟩ := hback X' (Problem.mem_solutions_id.2 rfl)
    exact ⟨Y, hY, (hj X.oracle .oracle Φ X X' (computesCharFun_oracle X) hΦ).subst hΨ⟩
  · rintro ⟨Ψ, h⟩
    obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
    refine ⟨.oracle, Ψ.subst cL, fun X hX => ?_⟩
    obtain ⟨Y, hY, hΨ⟩ := h X hX
    exact ⟨X, by simp, computesCharFun_oracle X, fun Y' _ =>
      ⟨Y, hY, (hcL X Y').subst hΨ⟩⟩

/-- A problem codes the jump exactly when `Problem.tj` computably reduces to it. -/
theorem codesJump_iff_tj_computableReducible {P : Problem} :
    P.CodesJump ↔ Problem.tj ≤_c P := by
  constructor
  · intro h A _
    obtain ⟨X, hX, hXA, hsol⟩ := Problem.codesJump_iff.1 h A
    exact ⟨X, hX, hXA, fun Y hY => ⟨A.jump, Problem.mem_solutions_tj.2 rfl,
      (hsol Y hY).trans (Set.join_turingReducible
        Set.turingReducible_join_right Set.turingReducible_join_left)⟩⟩
  · intro h
    exact h.codesJump Problem.tj_codesJump

/-- The identity problem strongly Weihrauch-reduces to the Turing jump problem. -/
theorem id_strongWeihrauchReducible_tj : Problem.id ≤_sW Problem.tj := by
  obtain ⟨f, hf, -, hfj⟩ := Set.exists_primrec_oneOneReducible_jump_uniform
  obtain ⟨Ψ, hΨ⟩ := exists_code_computesCharFun_preimage hf.to_comp
  refine ⟨.oracle, Ψ, fun X _ =>
    ⟨X, by simp, computesCharFun_oracle X, fun Y hY => ⟨X, Problem.mem_solutions_id.2 rfl, ?_⟩⟩⟩
  rw [Problem.mem_solutions_tj.1 hY]
  have hpre : f ⁻¹' X.jump = X := Set.ext fun x => (hfj X x).symm
  simpa [hpre] using hΨ X.jump

/-- The Turing jump problem does not `ω`-model reduce to the identity problem: the computable
sets `REC` form a Turing ideal satisfying `Problem.id` but not `Problem.tj`. -/
theorem not_tj_omegaModelReducible_id : ¬Problem.tj ≤_ω Problem.id := by
  intro h
  have htj := h REC isTuringIdeal_REC (modelsProblem_id REC)
  have hjump := modelsProblem_tj_iff.1 htj ∅ isTuringIdeal_REC.empty_mem
  exact Set.not_computablePred_mem_jump ∅ (mem_REC.1 hjump)

end TauCeti.ReverseMathematics
