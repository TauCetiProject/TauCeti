/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertIdeal.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Scalar extension of the invariant polynomials of a comodule

Let `G = Spec H` be an affine monoid over a commutative ring `R`, and let `M` be an `H`-comodule.
Then `Sym M` is an `H`-comodule algebra, and its coinvariants are the invariant polynomial functions
on the `G`-scheme `V = Spec (Sym M)`. The Hilbert ideal of the coinvariants is the ideal of the
scheme-theoretic zero fibre of the quotient map from `V` to the spectrum of the coinvariants.

Let `S` be a commutative `R`-algebra. The isomorphism `S ⊗ Sym M ≃ Sym (S ⊗ M)` respects the
coactions of `S ⊗ H`. So if `S` is flat over `R`, then the invariant polynomials over `S` are the
scalar extension of those over `R`, and the zero fibre over `S` is the base change of the zero fibre
over `R`. Flatness is necessary in general, because taking invariants does not commute with
arbitrary base change.

## Main results

* `TauCeti.ComoduleAlgebra.coact_scalarTensorBialgEquiv`: the isomorphism
  `S ⊗ Sym M ≃ Sym (S ⊗ M)` respects the coactions.
* `TauCeti.ComoduleAlgebra.baseChangeHom_mem_coinvariants`: an invariant polynomial over `R` is
  invariant over every `S`.
* `TauCeti.ComoduleAlgebra.map_baseChange_coinvariants_symmetricAlgebra`: invariant polynomials
  commute with flat scalar extension.
* `TauCeti.ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_baseChange`: the ideal of the
  zero fibre commutes with flat scalar extension.
* `TauCeti.ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_baseChange_le_ker_lift_iff`:
  the points of the zero fibre over `S` are its points over `R`.

## References

* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Advances in Mathematics 26 (1977),
  225–274.
-/

public section

open scoped TensorProduct
open SymmetricAlgebra (scalarTensorBialgEquiv baseChangeHom)

namespace TauCeti.ComoduleAlgebra

attribute [local instance] symmetricAlgebra scalarExtension

section Semiring

variable (R : Type*) {H M : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [CommSemiring H] [Bialgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- The isomorphism `Sym (S ⊗ M) ≃ S ⊗ Sym M` respects the coactions of `S ⊗ H`. -/
theorem coact_scalarTensorBialgEquiv_symm (z : SymmetricAlgebra S (S ⊗[R] M)) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    Comodule.coact (R := S) (C := S ⊗[R] H)
        ((scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.symm z) =
      Algebra.TensorProduct.map
        (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.symm.toAlgHom (AlgHom.id S _)
        (Comodule.coact (R := S) (C := S ⊗[R] H) z) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  let f : Comodule.Hom S (S ⊗[R] H) (S ⊗[R] M) (S ⊗[R] SymmetricAlgebra R M) :=
    { toLinearMap := (SymmetricAlgebra.ι R M).baseChange S
      map_coact := TensorProduct.AlgebraTensorModule.ext fun s m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, coact_scalarExtension,
          Comodule.baseChange_coact, Comodule.baseChangeCoact_tmul, Algebra.TensorProduct.map_tmul,
          coactAlgHom_apply, symmetricAlgebra_coact, AlgHom.toLinearMap_apply,
          Comodule.symmetricAlgebraCoact_ι]
        induction Comodule.coact (R := R) (C := H) m with
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul m h => simp }
  have h : (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.symm.toAlgHom =
      SymmetricAlgebra.lift f.toLinearMap := by
    refine SymmetricAlgebra.algHom_ext (TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_)
    have h₁ := SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul (k := R) s m
    have h₂ := SymmetricAlgebra.lift_ι_apply f.toLinearMap (s ⊗ₜ[R] m)
    exact h₁.trans h₂.symm
  have hz := coact_lift f z
  rw [← h] at hz
  exact hz

/-- **The isomorphism `S ⊗ Sym M ≃ Sym (S ⊗ M)` respects the coactions** of `S ⊗ H`. -/
theorem coact_scalarTensorBialgEquiv (z : S ⊗[R] SymmetricAlgebra R M) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    Comodule.coact (R := S) (C := S ⊗[R] H)
        ((scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv z) =
      Algebra.TensorProduct.map
        (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom (AlgHom.id S _)
        (Comodule.coact (R := S) (C := S ⊗[R] H) z) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  exact coact_symm_apply
    (e := (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.symm)
    (coact_scalarTensorBialgEquiv_symm R S) z

/-- An invariant polynomial over `R` is invariant over every commutative `R`-algebra `S`. -/
theorem baseChangeHom_mem_coinvariants {p : SymmetricAlgebra R M}
    (hp : p ∈ coinvariants R H (SymmetricAlgebra R M)) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    baseChangeHom R M S p ∈ coinvariants S (S ⊗[R] H) (SymmetricAlgebra S (S ⊗[R] M)) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  have h := map_mem_coinvariants
    (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom
    (coact_scalarTensorBialgEquiv (H := H) R S)
    (coinvariantsScalarExtension R H (SymmetricAlgebra R M) S (1 ⊗ₜ ⟨p, hp⟩)).property
  simpa [SymmetricAlgebra.scalarTensorBialgEquiv_tmul] using h

end Semiring

section Flat

variable (R : Type*) {H M : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] [CommRing H] [Bialgebra R H] [AddCommGroup M] [Module R M] [Comodule R H M]

/-- **Invariant polynomials commute with flat scalar extension.** The isomorphism
`S ⊗ Sym M ≃ Sym (S ⊗ M)` maps the scalar extension of the coinvariants of `Sym M` onto the
coinvariants of `Sym (S ⊗ M)`. -/
theorem map_baseChange_coinvariants_symmetricAlgebra :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    ((coinvariants R H (SymmetricAlgebra R M)).baseChange S).map
      (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom =
    coinvariants S (S ⊗[R] H) (SymmetricAlgebra S (S ⊗[R] M)) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  refine le_antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact map_mem_coinvariants
      (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom
      (coact_scalarTensorBialgEquiv (H := H) R S) (coe_coinvariantsScalarExtension S z ▸
        (coinvariantsScalarExtension R H (SymmetricAlgebra R M) S z).property)
  · have hp' := map_mem_coinvariants
      (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.symm.toAlgHom
      (coact_scalarTensorBialgEquiv_symm (H := H) R S) hp
    obtain ⟨z, hz⟩ :=
      (coinvariantsScalarExtensionEquiv R H (SymmetricAlgebra R M) S).surjective ⟨_, hp'⟩
    exact ⟨_, ⟨z, (coe_coinvariantsScalarExtensionEquiv S z).symm.trans (congrArg Subtype.val hz)⟩,
      (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.apply_symm_apply p⟩

/-- **The zero fibre commutes with flat scalar extension.** The Hilbert ideal of the invariant
polynomials over `S` is generated by the Hilbert ideal of the invariant polynomials over `R`. -/
theorem symmetricAlgebraHilbertIdeal_coinvariants_baseChange :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    (coinvariants S (S ⊗[R] H) (SymmetricAlgebra S (S ⊗[R] M))).symmetricAlgebraHilbertIdeal =
      (coinvariants R H (SymmetricAlgebra R M)).symmetricAlgebraHilbertIdeal.map
        (baseChangeHom R M S) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  rw [← map_baseChange_coinvariants_symmetricAlgebra,
    Subalgebra.symmetricAlgebraHilbertIdeal_map_baseChange]

/-- **The points of the zero fibre over a flat `R`-algebra `S`.** Let `A` be an `S`-algebra. An
`S`-linear map `ψ : S ⊗ M → A` lies on the zero fibre over `S` if and only if its restriction to `M`
lies on the zero fibre over `R`. -/
theorem symmetricAlgebraHilbertIdeal_coinvariants_baseChange_le_ker_lift_iff {A : Type*}
    [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {ψ : S ⊗[R] M →ₗ[S] A} :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    (coinvariants S (S ⊗[R] H) (SymmetricAlgebra S (S ⊗[R] M))).symmetricAlgebraHilbertIdeal ≤
        RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) ↔
      (coinvariants R H (SymmetricAlgebra R M)).symmetricAlgebraHilbertIdeal ≤
        RingHom.ker (SymmetricAlgebra.lift (ψ.restrictScalars R ∘ₗ TensorProduct.mk R S M 1) :
          _ →+* A) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  rw [symmetricAlgebraHilbertIdeal_coinvariants_baseChange, Ideal.map_le_iff_le_comap]
  refine iff_of_eq (congrArg _ (Ideal.ext fun p ↦ ?_))
  simp [SymmetricAlgebra.lift_baseChangeHom]

end Flat

end TauCeti.ComoduleAlgebra
