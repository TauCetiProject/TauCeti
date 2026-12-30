/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Staircase
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TwistingElement
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine

/-!
# Twisting elements of general linear and unitary groups

For the diagonal root datum of `GL_{n+1}` with the trivial action, the twisting elements are the
characters `(n, n - 1, …, 0) + c (1, …, 1)` for `c : ℤ`, the translates of the staircase by the
powers of the determinant. There is one for every `n`, although half the sum of the positive roots
is a character only if `n` is even.

A quasi-split unitary group in `n + 1` variables has the same root datum, but here some elements act
by the opposition automorphism `RootPairing.oppositionAut`, which is
`(a_1, …, a_{n+1}) ↦ (-a_{n+1}, …, -a_1)`. The only possible twisting element is then half the sum
of the positive roots (`RootPairing.Base.isTwistingElement_iff_two_smul_eq_of_eq_oppositionAut`), so
there is one exactly when `n` is even. The existence of a twisting element thus depends on the
action, and not only on the root datum.

## Main results

* `TauCeti.GeneralLinear.isTwistingElement_one_iff`: the twisting elements for the trivial action.
* `TauCeti.GeneralLinear.exists_two_smul_eq_twoWeylVector_iff`: half the sum of the positive roots
  of `GL_{n+1}` is a character exactly when `n` is even.
* `TauCeti.GeneralLinear.oppositionAut_smul_apply`: the opposition automorphism in coordinates.
* `TauCeti.GeneralLinear.exists_isTwistingElement_iff_of_eq_oppositionAut`: for the unitary action,
  there is a twisting element exactly when `n` is even.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §5.2 (arXiv:1009.0785).
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {Γ : Type*} [Monoid Γ] {n : ℕ} {θ : ULift.{u} (Fin (n + 1)) →₀ ℤ}

/-- A character of the diagonal torus of `GL_{n+1}` pairs to `1` with every simple coroot exactly
when it is the translate of the staircase by a power of the determinant. -/
private theorem forall_coroot'_eq_one_iff :
    (∀ p ∈ (diagonalRootBase.{u} n).support, (diagonalRootDatum (n + 1)).coroot' p θ = 1) ↔
      ∃ c : ℤ, ∀ a, θ a = diagonalStaircase n a + c := by
  refine ⟨fun h ↦ ⟨(θ - diagonalStaircase n) ⟨0⟩, fun a ↦ ?_⟩, fun ⟨c, hc⟩ p hp ↦ ?_⟩
  · have hker : θ - diagonalStaircase n ∈ (diagonalRootDatum.{u} (n + 1)).corootKer :=
      mem_corootKer.mpr <| coroot'_eq_zero_of_forall_mem_support _ (diagonalRootBase n)
        fun p hp ↦ by rw [map_sub, h p hp, coroot'_diagonalStaircase n hp, sub_self]
    rw [← mem_corootKer_diagonalRootDatum_iff.mp hker a, sub_apply, add_sub_cancel]
  · rw [← coroot'_diagonalStaircase n hp, diagonalRootDatum_coroot'_apply,
      diagonalRootDatum_coroot'_apply, hc, hc, add_sub_add_right_eq_sub]

/-- **The twisting elements of `GL_{n+1}`** are the characters `(n, n - 1, …, 0) + c (1, …, 1)`, the
translates of the staircase by the powers of the determinant. -/
theorem isTwistingElement_one_iff :
    (diagonalRootBase.{u} n).IsTwistingElement (1 : Γ →* _) θ ↔
      ∃ c : ℤ, ∀ a, θ a = diagonalStaircase n a + c :=
  Base.isTwistingElement_one_iff.trans forall_coroot'_eq_one_iff

/-- **Half the sum of the positive roots of `GL_{n+1}` is a character exactly when `n` is even.** -/
theorem exists_two_smul_eq_twoWeylVector_iff :
    (∃ θ, (2 : ℤ) • θ = twoWeylVector (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n)) ↔
      Even n := by
  refine ⟨fun ⟨θ, h⟩ ↦ ?_, fun ⟨m, hm⟩ ↦
    ⟨Finsupp.equivFunOnFinite.symm fun a ↦ (m : ℤ) - (a.down : ℕ), ?_⟩⟩
  · have := DFunLike.congr_fun h ⟨0⟩
    rw [twoWeylVector_diagonalRootBase_apply, smul_apply, smul_eq_mul] at this
    simp only [Fin.val_zero] at this
    rw [Nat.even_iff]
    omega
  · ext a
    rw [twoWeylVector_diagonalRootBase_apply, smul_apply, smul_eq_mul,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    omega

/-- **The opposition automorphism of `GL_{n+1}`** acts on the characters of the diagonal torus by
`(a_1, …, a_{n+1}) ↦ (-a_{n+1}, …, -a_1)`. -/
theorem oppositionAut_smul_apply (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) (a : ULift.{u} (Fin (n + 1))) :
    (oppositionAut _ (diagonalRootBase.{u} n) • x) a = -x ⟨a.down.rev⟩ := by
  rw [oppositionAut_smul, neg_apply, longestElement_smul_apply]

/-- **A quasi-split unitary group in `n + 1` variables has a twisting element exactly when `n` is
even**, stated for its action on the root datum of `GL_{n+1}`: the action preserves the standard
base, and some element acts by the opposition automorphism, which is
`(a_1, …, a_{n+1}) ↦ (-a_{n+1}, …, -a_1)` by `TauCeti.GeneralLinear.oppositionAut_smul_apply`. -/
theorem exists_isTwistingElement_iff_of_eq_oppositionAut
    {μ : Γ →* (diagonalRootDatum.{u} (n + 1)).Aut} (hμ : ∀ σ, μ σ ∈ (diagonalRootBase n).basedAut)
    {σ : Γ} (hσ : μ σ = oppositionAut _ (diagonalRootBase n)) :
    (∃ θ, (diagonalRootBase n).IsTwistingElement μ θ) ↔ Even n := by
  simp_rw [Base.isTwistingElement_iff_two_smul_eq_of_eq_oppositionAut hμ hσ,
    exists_two_smul_eq_twoWeylVector_iff]

end TauCeti.GeneralLinear
