/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Projective modules are determined by a radical quotient

Projective modules over a ring whose submodule lattices are coatomic (for instance, finitely
generated projective modules) are determined by their reductions modulo an ideal in the Jacobson
radical.  Indeed, the quotient map from a projective module to its reduction
is a projective cover, and uniqueness of projective covers identifies the two projective modules.

This is the algebraic lifting step used when integral projective modules are compared through a
residue-field calculation.  The result applies to noncommutative rings and does not require the
ideal itself to be the whole Jacobson radical. Over a commutative ring, comparing with a free
module of the same rank shows that a finitely generated projective module whose reduction is free
is itself free; the same holds for base changes along a quotient map with kernel in the Jacobson
radical.

When the radical quotient `R ⧸ J` of the ring is finite, as for a finite ring or for the group
algebra of a finite group over `ℤ_p`, the radical quotient `P ⧸ J • P` of a finitely generated
module is semisimple and is determined by its composition factors. These are counted by the
numbers of maps from `P` to the simple modules, `#Hom(P, S) = #End(S) ^ [P ⧸ J • P : S]`, so a
finitely generated projective module is determined by the numbers `#Hom(P, S)`. This is the form in
which a computation of such counts, for instance through characters, identifies a projective
module.

## Main results

* `Ideal.nonempty_linearEquiv_of_quotient_smul_top`: two projective modules with coatomic
  submodule lattices (e.g. finitely generated ones) and isomorphic quotients by an ideal in the
  Jacobson radical are isomorphic.
* `Module.free_of_free_tensorProduct_of_ker_le_jacobson`: a finitely generated projective module
  whose reduction modulo an ideal in the Jacobson radical is free is free.
* `Module.free_tensorProduct_of_ker_le_jacobson`: the base change of a finitely generated
  projective module to `C` is free when its base change to a quotient of `C` by an ideal in the
  Jacobson radical is.
* `TauCeti.finite_quotient_jacobson_smul_top`: over a ring with finite radical quotient, the
  radical quotient of a finitely generated module is finite.
* `TauCeti.nonempty_linearEquiv_of_projective_of_natCard_linearMap_eq`: over a ring with finite
  radical quotient, two finitely generated projective modules with equally many maps to every
  simple module are isomorphic.

## References

See T. Y. Lam, *A First Course in Noncommutative Rings*, Section 24, for projective covers over
semiperfect rings and their uniqueness.
-/

public section

open TauCeti

namespace Ideal

universe u v w

variable {R : Type u} [Ring R] (I : Ideal R) (M : Type v) (N : Type w)
  [AddCommGroup M] [Module R M] [IsCoatomic (Submodule R M)] [Module.Projective R M]
  [AddCommGroup N] [Module R N] [IsCoatomic (Submodule R N)] [Module.Projective R N]

/-- **Projectives are determined by a radical quotient.** If `I` lies in the Jacobson radical of
`R`, then an `R`-linear equivalence between `M / IM` and `N / IN` implies that the projective
modules `M` and `N` are `R`-linearly equivalent, provided their submodule lattices are coatomic
(as is the case for finitely generated modules).

Only existence of the resulting equivalence is asserted: both quotient maps are projective covers
of the same reduced module, so uniqueness of projective covers identifies their sources. -/
theorem nonempty_linearEquiv_of_quotient_smul_top (hI : I ≤ Ring.jacobson R)
    (h : Nonempty
      ((M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] (N ⧸ (I • (⊤ : Submodule R N))))) :
    Nonempty (M ≃ₗ[R] N) := by
  let e := h.some
  have hMcover : IsProjectiveCover
      (e.toLinearMap ∘ₗ (I • (⊤ : Submodule R M)).mkQ) :=
    (isProjectiveCover_mkQ_iff_le_jacobson.mpr <|
      (Submodule.smul_mono hI le_rfl).trans (Ring.jacobson_smul_top_le R M)).comp
        e.surjective <| by
      rw [LinearMap.ker_eq_bot.mpr e.injective]
      exact isSuperfluous_bot
  have hNcover : IsProjectiveCover (I • (⊤ : Submodule R N)).mkQ :=
    isProjectiveCover_mkQ_iff_le_jacobson.mpr <|
      (Submodule.smul_mono hI le_rfl).trans (Ring.jacobson_smul_top_le R N)
  exact ⟨(hMcover.exists_linearEquiv hNcover).choose⟩

end Ideal

namespace Module

open TensorProduct

/-- **Freeness lifts along a radical quotient.** Let `S` be a quotient of a commutative ring `R` by
an ideal in the Jacobson radical. A finitely generated projective `R`-module `P` whose reduction
`S ⊗[R] P` is free over `S` is free over `R`. -/
theorem free_of_free_tensorProduct_of_ker_le_jacobson {R S P : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (hS : Function.Surjective (algebraMap R S))
    (hker : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R) [Module.Free S (S ⊗[R] P)] :
    Module.Free R P := by
  rcases subsingleton_or_nontrivial S with _ | _
  · -- Over the zero quotient the kernel is the whole ring, so `R` is the zero ring.
    have : Subsingleton (R ⧸ RingHom.ker (algebraMap R S)) :=
      (RingHom.quotientKerEquivOfSurjective hS).toEquiv.subsingleton
    have := Ideal.subsingleton_of_le_jacobson hker
    exact Module.Free.of_subsingleton' R P
  let ι := Module.Free.ChooseBasisIndex S (S ⊗[R] P)
  have : Finite ι := Module.Finite.finite_basis (Module.Free.chooseBasis S (S ⊗[R] P))
  -- The hypotheses are about `algebraMap R S`; the quotient API wants the algebra map
  -- `Algebra.ofId R S`, whose underlying ring hom is `algebraMap R S` (`Algebra.toRingHom_ofId`).
  let I := RingHom.ker (Algebra.ofId R S : R →+* S)
  have hI : I ≤ Ring.jacobson R := by simpa only [I, Algebra.toRingHom_ofId] using hker
  have hS' : Function.Surjective (Algebra.ofId R S) := by
    rwa [← AlgHom.coe_toRingHom, Algebra.toRingHom_ofId]
  -- The reduction `M ⧸ I • ⊤` of an `R`-module `M` is `S ⊗[R] M`.
  let q := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hS').toLinearEquiv
  let eP : (P ⧸ I • (⊤ : Submodule R P)) ≃ₗ[R] S ⊗[R] P :=
    (quotTensorEquivQuotSMul P I).symm ≪≫ₗ congr q (.refl R P)
  let eQ : ((ι →₀ R) ⧸ I • (⊤ : Submodule R (ι →₀ R))) ≃ₗ[R] S ⊗[R] (ι →₀ R) :=
    (quotTensorEquivQuotSMul (ι →₀ R) I).symm ≪≫ₗ congr q (.refl R (ι →₀ R))
  -- The reductions of `P` and of `ι →₀ R` are free over `S` on the same index set.
  let f : S ⊗[R] P ≃ₗ[S] S ⊗[R] (ι →₀ R) :=
    (Module.Free.chooseBasis S (S ⊗[R] P)).equiv
      (Algebra.TensorProduct.basis S (Finsupp.basisSingleOne (R := R) (ι := ι))) (.refl ι)
  obtain ⟨g⟩ := Ideal.nonempty_linearEquiv_of_quotient_smul_top I P (ι →₀ R) hI
    ⟨eP ≪≫ₗ f.restrictScalars R ≪≫ₗ eQ.symm⟩
  exact Module.Free.of_equiv g.symm

/-- **Freeness of a base change lifts along a radical quotient.** Let `C → S` be a surjection of
commutative `B`-algebras whose kernel lies in the Jacobson radical of `C`. If `P` is a finitely
generated projective `B`-module whose base change `S ⊗[B] P` is free over `S`, then its base change
`C ⊗[B] P` is free over `C`. -/
theorem free_tensorProduct_of_ker_le_jacobson {B C S P : Type*} [CommRing B] [CommRing C]
    [CommRing S] [Algebra B C] [Algebra C S] [Algebra B S] [IsScalarTower B C S] [AddCommGroup P]
    [Module B P] [Module.Finite B P] [Module.Projective B P]
    (hS : Function.Surjective (algebraMap C S))
    (hker : RingHom.ker (algebraMap C S) ≤ Ring.jacobson C) [Module.Free S (S ⊗[B] P)] :
    Module.Free C (C ⊗[B] P) := by
  have : Module.Free S (S ⊗[C] (C ⊗[B] P)) :=
    .of_equiv (AlgebraTensorModule.cancelBaseChange B C S S P).symm
  exact free_of_free_tensorProduct_of_ker_le_jacobson hS hker

end Module

namespace TauCeti

universe u v w

variable {R : Type u} [Ring R]

/-- **The radical quotient of a finitely generated module is finite** over a ring `R` whose radical
quotient `R ⧸ J` is finite. It is a finitely generated module over the semisimple ring `R ⧸ J`,
hence a finite product of simple modules, and simple modules are quotients of `R ⧸ J`. -/
theorem finite_quotient_jacobson_smul_top [Finite (R ⧸ Ring.jacobson R)] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Finite (M ⧸ Ring.jacobson R • (⊤ : Submodule R M)) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := isArtinian_of_finite
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have := isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  obtain ⟨n, m, hm, ⟨e⟩⟩ := IsSemisimpleModule.exists_linearEquiv_pi_quotient
    (R := R) (M ⧸ Ring.jacobson R • (⊤ : Submodule R M))
  have (i : Fin n) : Finite (R ⧸ m i) :=
    have : IsSimpleModule R (R ⧸ m i) := isSimpleModule_iff_isCoatom.mpr (hm i).out
    IsSimpleModule.finite_of_finite_quotient_jacobson (R := R) (R ⧸ m i)
  exact Finite.of_equiv _ e.symm.toEquiv

/-- **Projectives are determined by their maps to simple modules**, over a ring `R` whose radical
quotient `R ⧸ J` is finite (a finite ring, or the group algebra of a finite group over `ℤ_p`).
Two finitely generated projective `R`-modules `P` and `Q` are isomorphic as soon as, for every
simple module `S`, there are as many `R`-linear maps `P → S` as `Q → S`.

The number of maps `P → S` is `#End_R(S) ^ [P ⧸ J • P : S]`, and `End_R(S)` is a finite ring with
at least two elements, so the hypothesis says that the semisimple radical quotients of `P` and `Q`
have the same composition factors. They are then isomorphic, and projective covers lift the
isomorphism to `P ≃ Q`. -/
theorem nonempty_linearEquiv_of_projective_of_natCard_linearMap_eq
    [Finite (R ⧸ Ring.jacobson R)] (P : Type v) (Q : Type w)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (h : ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      Nat.card (P →ₗ[R] S) = Nat.card (Q →ₗ[R] S)) :
    Nonempty (P ≃ₗ[R] Q) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := isArtinian_of_finite
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have := isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) P
  have := isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) Q
  refine (Ring.jacobson R).nonempty_linearEquiv_of_quotient_smul_top P Q le_rfl
    (IsSemisimpleModule.nonempty_linearEquiv_of_jordanHolderMultiplicity_eq _ _ fun S _ _ _ ↦ ?_)
  -- `#Hom(P, S) = #End(S) ^ [P ⧸ J • P : S]`, where `End(S)` is finite with at least two elements.
  have := IsSimpleModule.finite_of_finite_quotient_jacobson (R := R) S
  have := IsSimpleModule.nontrivial R S
  refine Nat.pow_right_injective (Module.End.one_lt_natCard (R := R) (M := S)) ?_
  simp only [← natCard_linearMap_eq_pow_jordanHolderMultiplicity,
    Nat.card_congr
      (linearMapQuotientSMulTopEquiv ℕ _ (IsSemisimpleModule.jacobson_le_annihilator R S)).toEquiv]
  exact h S

end TauCeti
