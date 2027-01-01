/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange

/-!
# Cocharacters are defined over finitely generated subalgebras

Let `G = Spec H` be an affine group of finite type over a commutative ring `R`, and let `S` be a
commutative `R`-algebra. A cocharacter of `G_S` involves only finitely many elements of `S`, namely
the coefficients of the Laurent polynomials that are the images of algebra generators of `H`. So it
is the base change of a cocharacter of `G_A` for every `R`-subalgebra `A` of `S` that contains these
elements, in particular for a finitely generated one.

## Main results

* `BialgHom.exists_finset_forall_exists_baseChangeCocharacter_comp_eq`: a cocharacter of `G_S` is
  defined over every subalgebra of `S` that contains a suitable finite set.

## References

* The Stacks Project, Tag 01ZC, for the general principle of descent to a finitely generated base.
-/

public section

open scoped TensorProduct

namespace BialgHom

/-- **A cocharacter is defined over a finitely generated subalgebra.** Let `H` be of finite type
over `R` and let `l` be a cocharacter of `Spec (S ⊗[R] H)`. There is a finite subset `t` of `S` such
that `l` is the base change of a cocharacter of `Spec (A ⊗[R] H)` for every `R`-subalgebra `A` of
`S` containing `t`. -/
theorem exists_finset_forall_exists_baseChangeCocharacter_comp_eq {R S H : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring H] [Bialgebra R H]
    [Algebra.FiniteType R H]
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    ∃ t : Finset S, ∀ A : Subalgebra R S, (t : Set S) ⊆ A →
      ∃ l₀ : A ⊗[R] H →ₐc[A] LaurentPolynomial A, (l₀.baseChangeCocharacter S).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R A H S).symm.toBialgHom =
          l := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  let ψ : H →ₐ[R] LaurentPolynomial S := (l : S ⊗[R] H →ₐ[S] _).restrictScalars R |>.comp
    Algebra.TensorProduct.includeRight
  refine ⟨s.biUnion fun h ↦ (ψ h).coeff.support.image (ψ h).coeff, fun A hA ↦ ?_⟩
  let ι : LaurentPolynomial A →ₐ[R] LaurentPolynomial S :=
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId A S)).restrictScalars R
  have hι : Function.Injective ι := AddMonoidAlgebra.map_injective _ Subtype.val_injective
  have hψ (h : H) : ψ h ∈ ι.range := by
    suffices Algebra.adjoin R (s : Set H) ≤ ι.range.comap ψ from this (hs ▸ Algebra.mem_top)
    refine Algebra.adjoin_le fun h hh ↦ ?_
    have hc (n : ℤ) : (ψ h).coeff n ∈ A := by
      by_cases hn : n ∈ (ψ h).coeff.support
      · exact hA (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _ hn⟩)
      · simp [Finsupp.notMem_support_iff.mp hn]
    have h : ψ h ∈ Set.range (AddMonoidAlgebra.map (M := ℤ) (algebraMap A S : A →+ S)) := by
      rw [AddMonoidAlgebra.range_map]
      exact fun n ↦ ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy⟩
  refine exists_baseChangeCocharacter_comp_eq Subtype.val_injective l
    ((AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (ψ.codRestrict ι.range hψ)) fun h ↦ ?_
  exact congrArg Subtype.val ((AlgEquiv.ofInjective ι hι).apply_symm_apply ⟨ψ h, hψ h⟩)

end BialgHom
