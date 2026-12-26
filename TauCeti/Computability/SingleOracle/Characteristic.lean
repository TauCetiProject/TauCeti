/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.Primrec.Basic
import TauCeti.Data.PFun.Basic

/-!
# Characteristic-oracle computation

This file defines `TauCeti.Oracle.Single.ComputesCharFun O Φ Y`, stating that the single-oracle
program `Φ` computes the characteristic oracle `Y.oracle` relative to the partial oracle `O`. It
provides the basic combinators for constructing and composing such computations: the identity
instruction `Code.oracle`, query substitution, uniform preimages under computable functions, and
projection from and construction of parity joins.

## Main definitions

* `TauCeti.Oracle.Single.ComputesCharFun`: a single-oracle program computes a set's characteristic
  oracle relative to an oracle.

## Main results

* `TauCeti.Oracle.Single.computesCharFun_oracle`: `Code.oracle` computes any set relative to its
  own oracle.
* `TauCeti.Oracle.Single.ComputesCharFun.subst`: composition via query substitution.
* `TauCeti.Oracle.Single.ComputesCharFun.turingReducible`: sets computed by a program reduce to
  the oracle.
* `TauCeti.Oracle.Single.ComputesCharFun.unique`: a program relative to a fixed oracle computes at
  most one set.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_preimage`: uniform computation of computable
  preimages.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_join_left`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_right`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join`: uniform projections from and
  construction of parity joins.
-/

public section

namespace TauCeti.Oracle.Single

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

/-- For any computable function `f : ℕ → ℕ`, there is a single program uniformly computing the
preimage `f ⁻¹' A` relative to any set oracle `A`. -/
theorem exists_code_computesCharFun_preimage {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ A : Set ℕ, ComputesCharFun A.oracle c (f ⁻¹' A) := by
  classical
  obtain ⟨d, hd⟩ := Code.exists_code_of_computable hf
  refine ⟨.comp .oracle d, fun A => funext fun n => ?_⟩
  rw [Code.eval_comp_oracle (hd _ n), Set.oracle_apply, Set.oracle_apply]
  congr 1

/-- There is a single program extracting the left component from any parity join `A ⊕ B`. -/
theorem exists_code_computesCharFun_join_left :
    ∃ c : Code, ∀ A B : Set ℕ, ComputesCharFun (A.join B).oracle c A := by
  obtain ⟨c, hc⟩ := exists_code_computesCharFun_preimage (f := fun n => 2 * n)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  refine ⟨c, fun A B => ?_⟩
  have h := hc (A.join B)
  rwa [show (fun n => 2 * n) ⁻¹' (A.join B) = A from Set.ext fun _ => Set.two_mul_mem_join] at h

/-- There is a single program extracting the right component from any parity join `A ⊕ B`. -/
theorem exists_code_computesCharFun_join_right :
    ∃ c : Code, ∀ A B : Set ℕ, ComputesCharFun (A.join B).oracle c B := by
  obtain ⟨c, hc⟩ := exists_code_computesCharFun_preimage (f := fun n => 2 * n + 1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  refine ⟨c, fun A B => ?_⟩
  have h := hc (A.join B)
  rwa [show (fun n => 2 * n + 1) ⁻¹' (A.join B) = B from
    Set.ext fun _ => Set.two_mul_add_one_mem_join] at h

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

end TauCeti.Oracle.Single
