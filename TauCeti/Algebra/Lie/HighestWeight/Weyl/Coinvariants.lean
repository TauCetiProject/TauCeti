/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Equidistribution
public import TauCeti.LinearAlgebra.RootSystem.Coinvariants

/-!
# Uniform weight equidistribution on elliptic coinvariant kernels

For highest weight `2m · 2ρ`, the constant in the weight equidistribution estimate can
be chosen simultaneously for *all* quotients of the root lattice killed by a given
positive integer `n`. Apply `TauCeti.weightPushforward_sum_abs_sub_uniform_le` once to
the root lattice modulo `n`. Every further quotient contracts the distance to uniform.

In particular, identify the roots of the Lie algebra with the coroots of an integral
root datum. The estimate then holds on the kernels `ker(N_Γ → (N/Q)_Γ)`, where `N` is the
cocharacter lattice and `Q` the coroot lattice, with one constant for all elliptic actions.
Only a surjection of the two lattices is needed. The bound uses the factorial of the
number of coroots, so no enumeration of torus types is required for this lattice estimate.

## References

* C. Fu, *Stability of elliptic Fargues–Scholze L-packets*, arXiv:2501.00652, §§3.2–3.3.
* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum Math. Pi 14
  (2026), proof of Lemma 2.6.
-/

public section

namespace RootPairing.Base

open LieAlgebra Module Representation TauCeti

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-- **Uniformity on elliptic coinvariant kernels.** Fix an integral root datum and a
Lie root system. Push the normalized weight multiplicities along any surjection onto
the coroot lattice and then to the kernel of `N_Γ → (N/Q)_Γ`. The same constant works for
all such surjections and all coroot-permuting actions with central fixed cocharacters. -/
theorem weightPushforward_sum_abs_sub_uniform_le_ker_coinvariantsMap_mkQ
    (b : (IsKilling.rootSystem H).Base) {ι X N : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup N] (P : RootPairing ι ℤ X N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Γ : Type*) [Group Γ] (ρ : Representation ℤ Γ N)
      (hρ : ∀ g, Set.MapsTo (ρ g) (Set.range P.coroot) (Set.range P.coroot))
      (hell : ρ.invariants ≤ P.flip.corootKer),
      let U := P.corootSubrepresentation ρ hρ
      let A := LinearMap.ker (Coinvariants.map ρ _ U.mkQ)
      let _ : Fintype A := @Fintype.ofFinite _ (P.finite_ker_coinvariantsMap_mkQ ρ hρ hell)
      ∀ (φ : AddSubgroup.closure (Set.range (IsKilling.rootSystem H).root) →+ P.corootSpan ℤ),
      Function.Surjective φ → ∀ m : ℕ, 1 ≤ m →
      ∀ (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
        [FiniteDimensional K M] (v : M),
        IsHighestWeightVector b
          ((2 * m : ℕ) • twoWeylVector (IsKilling.rootSystem H) b) v →
        LieSubmodule.lieSpan K L {v} = ⊤ →
        ∑ a : A, |normalizedWeightPushforward M (U.toCoinvariantsKer ∘ φ) a -
          1 / (Fintype.card A : ℝ)| ≤ C / m := by
  have : NeZero (Nat.card ι).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  obtain ⟨C, hC, hbound⟩ := b.weightPushforward_sum_abs_sub_uniform_le_of_nsmul_eq_zero
    (Nat.card ι).factorial
  refine ⟨C, hC, ?_⟩
  intro Γ _ ρ hρ hell U A inst φ hφ
  exact hbound A (P.factorial_smul_ker_coinvariantsMap_mkQ_eq_zero ρ hρ hell)
    (U.toCoinvariantsKer.toAddMonoidHom.comp φ) (U.toCoinvariantsKer_surjective.comp hφ)

end RootPairing.Base
