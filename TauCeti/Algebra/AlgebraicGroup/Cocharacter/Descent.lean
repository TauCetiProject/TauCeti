/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.MonoidAlgebra.SubalgebraCoefficients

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
  choose t ht using fun h ↦ AddMonoidAlgebra.exists_finset_mem_range_mapAlgHom (R := R) (ψ h)
  refine ⟨s.biUnion t, fun A hA ↦ ?_⟩
  let ι : LaurentPolynomial A →ₐ[R] LaurentPolynomial S := AddMonoidAlgebra.mapAlgHom ℤ A.val
  have hι : Function.Injective ι := AddMonoidAlgebra.map_injective _ Subtype.val_injective
  have hψ (h : H) : ψ h ∈ ι.range := by
    suffices Algebra.adjoin R (s : Set H) ≤ ι.range.comap ψ from this (hs ▸ Algebra.mem_top)
    exact Algebra.adjoin_le fun h hh ↦ ht h A fun x hx ↦ hA (Finset.mem_biUnion.mpr ⟨h, hh, hx⟩)
  obtain ⟨f, hf⟩ := (AlgHom.range_comp_left_of_injective ι hι).ge fun h ↦ (hψ h :)
  refine exists_baseChangeCocharacter_comp_eq Subtype.val_injective l f fun h ↦ ?_
  have hfh : ι (f h) = l (1 ⊗ₜ h) := by simpa [ψ] using DFunLike.congr_fun hf h
  rw [← hfh]
  ext n
  simp [ι, Algebra.ofId_apply]

end BialgHom
