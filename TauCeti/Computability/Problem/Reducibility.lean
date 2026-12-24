/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Basic
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.SingleOracle.Substitution.Basic
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
import TauCeti.Computability.Primrec.Basic
import TauCeti.Data.PFun.Basic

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

Uniform reductions are stated via `ComputesCharFun O Φ Y`, meaning that the single-oracle program
`Φ` computes the characteristic oracle `Y.oracle` relative to `O`. The file supplies the basic
combinators for `ComputesCharFun` (identity, substitution, projection from and construction of
parity joins), proves that all five relations are preorders with the expected implications
`≤_sW → ≤_W → ≤_c → ≤_ω` and `≤_sW → ≤_sc → ≤_c`, characterizes `Problem.id` and `Problem.tj`
via the complexity predicates of `TauCeti.Computability.Problem.Basic`, records how `≤_c` and
`≤_ω` preserve totality and those predicates, and establishes `Problem.id ≤_sW Problem.tj` and
`¬Problem.tj ≤_ω Problem.id`.

## Main definitions

* `TauCeti.ReverseMathematics.ComputesCharFun`: a single-oracle program computes a set's
  characteristic oracle relative to an oracle.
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

* `IsPreorder` instances for all five reducibilities.
* `StrongWeihrauchReducible.weihrauchReducible`,
  `StrongWeihrauchReducible.strongComputableReducible`,
  `WeihrauchReducible.computableReducible`,
  `StrongComputableReducible.computableReducible`,
  `ComputableReducible.omegaModelReducible`: the hierarchy implications.
* `admitsComputableSolutions_iff_computableReducible_id`,
  `weihrauchReducible_id_iff`,
  `codesJump_iff_tj_computableReducible`: characterizations of `Problem.id` and `Problem.tj`.
* `OmegaModelReducible.isTotal`,
  `ComputableReducible.admitsComputableSolutions`,
  `ComputableReducible.codesJump`,
  `ComputableReducible.admitsLowSolutions`,
  `ComputableReducible.admitsConeAvoidance`: preservation of totality and complexity predicates.
* `id_strongWeihrauchReducible_tj`, `not_tj_omegaModelReducible_id`: strict separation of
  `Problem.id` and `Problem.tj`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 4.2, 4.3, 4.4 and 4.6.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-! ### Characteristic-oracle computation -/

/-- The single-oracle program `Φ` computes the characteristic oracle of `Y` relative to `O`. -/
def ComputesCharFun (O : ℕ →. ℕ) (Φ : Code) (Y : Set ℕ) : Prop :=
  Code.eval O Φ = Y.oracle

/-- Unfolding characterization of `ComputesCharFun`. -/
theorem computesCharFun_iff {O : ℕ →. ℕ} {Φ : Code} {Y : Set ℕ} :
    ComputesCharFun O Φ Y ↔ Code.eval O Φ = Y.oracle :=
  Iff.rfl

/-- The `oracle` instruction computes any set relative to its own oracle. -/
@[simp]
theorem computesCharFun_oracle (X : Set ℕ) : ComputesCharFun X.oracle Code.oracle X :=
  Code.eval_oracle

/-- Composition of characteristic-oracle computations via query substitution. -/
theorem ComputesCharFun.subst {O : ℕ →. ℕ} {Φ Ψ : Code} {X Y : Set ℕ}
    (hΦ : ComputesCharFun O Φ X) (hΨ : ComputesCharFun X.oracle Ψ Y) :
    ComputesCharFun O (Ψ.subst Φ) Y := by
  rw [computesCharFun_iff, Code.eval_subst, hΦ, hΨ]

/-- A set computed by a single-oracle program relative to `O` is Turing reducible to `O`. -/
theorem ComputesCharFun.turingReducible {O : ℕ →. ℕ} {Φ : Code} {Y : Set ℕ}
    (h : ComputesCharFun O Φ Y) : TuringReducible Y.oracle O :=
  Code.turingReducible_iff_exists_code.2 ⟨Φ, h⟩

/-- A program relative to a fixed oracle computes at most one set. -/
theorem ComputesCharFun.unique {O : ℕ →. ℕ} {Φ : Code} {X Y : Set ℕ}
    (hX : ComputesCharFun O Φ X) (hY : ComputesCharFun O Φ Y) : X = Y :=
  Set.oracle_injective (hX.symm.trans hY)

/-- There is a single program extracting the left component from any parity join `A ⊕ B`. -/
theorem exists_code_computesCharFun_join_left :
    ∃ c : Code, ∀ A B : Set ℕ, ComputesCharFun (A.join B).oracle c A := by
  classical
  obtain ⟨d, hd⟩ := Code.exists_code_of_computable (g := fun n => 2 * n)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  refine ⟨.comp .oracle d, fun A B => funext fun n => ?_⟩
  rw [Code.eval_comp_oracle (hd _ n), Set.oracle_apply, Set.oracle_apply]
  congr 1
  simp [Set.indicator_apply]

/-- There is a single program extracting the right component from any parity join `A ⊕ B`. -/
theorem exists_code_computesCharFun_join_right :
    ∃ c : Code, ∀ A B : Set ℕ, ComputesCharFun (A.join B).oracle c B := by
  classical
  obtain ⟨d, hd⟩ := Code.exists_code_of_computable (g := fun n => 2 * n + 1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  refine ⟨.comp .oracle d, fun A B => funext fun n => ?_⟩
  rw [Code.eval_comp_oracle (hd _ n), Set.oracle_apply, Set.oracle_apply]
  congr 1
  simp [Set.indicator_apply]

/-- There is a uniform program combinator computing the parity join `A ⊕ B` from programs
computing `A` and `B` relative to the same oracle. -/
theorem exists_code_computesCharFun_join :
    ∃ f : Code → Code → Code,
      ∀ (O : ℕ →. ℕ) (c₁ c₂ : Code) (A B : Set ℕ),
        ComputesCharFun O c₁ A → ComputesCharFun O c₂ B →
          ComputesCharFun O (f c₁ c₂) (A.join B) := by
  classical
  obtain ⟨h, hh⟩ := Code.exists_code_of_computable (g := fun n => n / 2)
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  obtain ⟨s, hs⟩ := Code.exists_code_of_computable Primrec.unpair_parity_select.to_comp
  refine ⟨fun c₁ c₂ => .comp s (.pair (.pair .left .right) (.pair (.comp c₁ h) (.comp c₂ h))),
    fun O c₁ c₂ A B h₁ h₂ => funext fun n => ?_⟩
  have he₁ : Code.eval O (.comp c₁ h) n = Part.some (A.indicator 1 (n / 2)) := by
    rw [Code.eval_comp, hh, PFun.some_bind, h₁, Set.oracle_apply]
  have he₂ : Code.eval O (.comp c₂ h) n = Part.some (B.indicator 1 (n / 2)) := by
    rw [Code.eval_comp, hh, PFun.some_bind, h₂, Set.oracle_apply]
  have hp : Code.eval O (.pair (.comp c₁ h) (.comp c₂ h)) n =
      Part.some (Nat.pair (A.indicator 1 (n / 2)) (B.indicator 1 (n / 2))) := by
    rw [Code.eval_pair_of_left_eq_some he₁, he₂, Part.map_some]
  rw [Code.eval_comp_pair (Code.eval_pair_left_right n ▸ Part.mem_some n) (hp ▸ Part.mem_some _),
    hs, Set.oracle_apply]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp [hn, Set.indicator_apply, Set.mem_join]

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

@[refl]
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

@[refl]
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

@[refl]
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

@[refl]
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

@[refl]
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

/-! ### Implications between reducibilities -/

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

/-- Computable reducibility preserves coding the jump upward. -/
theorem ComputableReducible.codesJump {P Q : Problem} (h : P ≤_c Q) (hP : P.CodesJump) :
    Q.CodesJump := by
  rw [Problem.codesJump_iff] at hP ⊢
  intro A
  obtain ⟨X, hX, hXA, hsol⟩ := hP A
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  refine ⟨X', hX', hX'X.trans hXA, fun Y' hY' => ?_⟩
  obtain ⟨Y, hY, hYred⟩ := hback Y' hY'
  refine (hsol Y hY).trans (Set.join_turingReducible ?_ Set.turingReducible_join_right)
  exact hYred.trans (Set.join_turingReducible
    (hXA.trans Set.turingReducible_join_right) Set.turingReducible_join_left)

/-- Computable reducibility preserves admitting low solutions downward. -/
theorem ComputableReducible.admitsLowSolutions {P Q : Problem} (h : P ≤_c Q)
    (hQ : Q.AdmitsLowSolutions) : P.AdmitsLowSolutions := by
  rw [Problem.admitsLowSolutions_iff] at hQ ⊢
  intro A X hX hXA
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  obtain ⟨Y', hY', hY'low⟩ := hQ A X' hX' (hX'X.trans hXA)
  obtain ⟨Y, hY, hYred⟩ := hback Y' hY'
  have hYA : TuringReducible (Y.join A).oracle (Y'.join A).oracle :=
    Set.join_turingReducible
      (hYred.trans (Set.join_turingReducible
        (hXA.trans Set.turingReducible_join_right) Set.turingReducible_join_left))
      Set.turingReducible_join_right
  exact ⟨Y, hY, (Set.turingReducible_jump_jump hYA).trans hY'low⟩

/-- Computable reducibility preserves admitting cone avoidance downward. -/
theorem ComputableReducible.admitsConeAvoidance {P Q : Problem} (h : P ≤_c Q)
    (hQ : Q.AdmitsConeAvoidance) : P.AdmitsConeAvoidance := by
  rw [Problem.admitsConeAvoidance_iff] at hQ ⊢
  intro A C X hCA hX hXA
  obtain ⟨X', hX', hX'X, hback⟩ := h X hX
  obtain ⟨Y', hY', hY'avoid⟩ := hQ A C X' hCA hX' (hX'X.trans hXA)
  obtain ⟨Y, hY, hYred⟩ := hback Y' hY'
  refine ⟨Y, hY, fun hC => hY'avoid (hC.trans (Set.join_turingReducible ?_
    Set.turingReducible_join_right))⟩
  exact hYred.trans (Set.join_turingReducible
    (hXA.trans Set.turingReducible_join_right) Set.turingReducible_join_left)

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
  classical
  obtain ⟨p, hp⟩ := Code.exists_forall_eval_eq_of_partrec Nat.Partrec.ppred
  let q : Code := .comp p .oracle
  obtain ⟨Ψ, hΨ⟩ := Code.exists_code_of_computable (g := fun x => q.haltingIndex x)
    (Code.primrec₂_haltingIndex.comp (Primrec.const q) Primrec.id).to_comp
  refine ⟨.oracle, .comp .oracle Ψ, fun X _ =>
    ⟨X, by simp, computesCharFun_oracle X, fun Y hY => ⟨X, Problem.mem_solutions_id.2 rfl, ?_⟩⟩⟩
  rw [Problem.mem_solutions_tj.1 hY]
  funext x
  rw [Code.eval_comp_oracle (hΨ _ x), Set.oracle_apply, Set.oracle_apply,
    Set.indicator_apply, Set.indicator_apply]
  have hmem : q.haltingIndex x ∈ X.jump ↔ x ∈ X := by
    rw [Set.mem_jump, Code.ofNat_haltingIndex, Code.eval_fixInput]
    have hq : Code.eval X.oracle q x = X.oracle x >>= fun m => (Nat.ppred m : Part ℕ) := by
      rw [Code.eval_comp, Code.eval_oracle, hp]
    rw [hq]
    by_cases hx : x ∈ X <;> simp [hx, Option.isSome_iff_exists, Nat.ppred_eq_some]
  simp [hmem]

/-- The Turing jump problem does not `ω`-model reduce to the identity problem: the computable
sets `REC` form a Turing ideal satisfying `Problem.id` but not `Problem.tj`. -/
theorem not_tj_omegaModelReducible_id : ¬Problem.tj ≤_ω Problem.id := by
  intro h
  have htj := h REC isTuringIdeal_REC (modelsProblem_id REC)
  have hjump := modelsProblem_tj_iff.1 htj ∅ isTuringIdeal_REC.empty_mem
  exact Set.not_computablePred_mem_jump ∅ (mem_REC.1 hjump)

end TauCeti.ReverseMathematics
