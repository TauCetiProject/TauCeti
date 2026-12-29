/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.OfInjective
public import TauCeti.FieldTheory.Galois.Algebra.Descent

/-!
# Galois descent of comodule algebras and torsors

Let `L / k` be a Galois extension, possibly of infinite degree, let `H` be a `k`-bialgebra, and let
`A` be an `L`-algebra with a right coaction `A → A ⊗[k] H`. Let `Gal(L/k)` act on `A` by a
continuous semilinear action that commutes with the coaction. Then the coaction restricts to the
`k`-algebra `A₀` of invariants, and the descent isomorphism `L ⊗[k] A₀ ≃ₐ[L] A` is an isomorphism of
comodule algebras when `L` acts by coinvariants. If `A` is the coordinate algebra of a torsor over
`L`, then `A₀` is the coordinate algebra of a torsor over `k`.

For a finite extension, `TauCeti.ComoduleAlgebra.galoisMap_bijective_of_fixedPoints` is the
statement about the Galois map alone.

## Main definitions

* `TauCeti.ContinuousSemilinearAction.invariantsComoduleAlgebra`: the comodule algebra of
  invariants, for an action that commutes with the coaction.

## Main results

* `TauCeti.ContinuousSemilinearAction.coact_baseChangeEquiv`: the descent isomorphism intertwines
  the coactions, when `L` acts by coinvariants.
* `TauCeti.ContinuousSemilinearAction.isTorsor_invariants`: the invariants of a torsor over `L` are
  a torsor over `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50 and Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.ContinuousSemilinearAction

open ComoduleAlgebra

variable {k L H A : Type*} [Field k] [Field L] [Algebra k L] [Semiring H] [Bialgebra k H]

section Semiring

variable [Semiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [ComoduleAlgebra k H A]
  (act : ContinuousSemilinearAction k L A)
  (h : ∀ σ a, Comodule.coact (R := k) (C := H) (act.ρ σ a) =
    (act.toRepresentation σ).rTensor H (Comodule.coact (R := k) (C := H) a))

include h in
/-- If the action commutes with the coaction, then the coaction sends an invariant element into the
image of `A₀ ⊗[k] H`, where `A₀` is the algebra of invariants. -/
theorem coact_mem_range_map_val (b : act.invariants) :
    Comodule.coact (R := k) (C := H) (act.invariants.val b) ∈
      (Algebra.TensorProduct.map act.invariants.val (AlgHom.id k H)).range :=
  letI := Algebra.semiringToRing (A := A) k
  letI := Algebra.semiringToRing (A := H) k
  coact_mem_range_map_of_forall_apply_eq
    (fun σ ↦ ⟨act.toRepresentation σ, LinearMap.ext fun a ↦ by
      simpa only [LinearMap.comp_apply, toRepresentation_apply, LinearMap.rTensor_def] using
        (h σ a).symm⟩) _
    (fun a ha ↦ ⟨⟨a, act.mem_invariants.mpr fun σ ↦ by simpa using ha σ⟩, rfl⟩)
    fun σ ↦ by simp

/-- The invariants of a continuous semilinear action that commutes with the coaction of `H`, as a
comodule algebra over `H`. It depends on the proof `h`, so it is not an instance. -/
@[implicit_reducible]
noncomputable def invariantsComoduleAlgebra : ComoduleAlgebra k H act.invariants :=
  letI := Algebra.semiringToRing (A := H) k
  ofInjective act.invariants.val Subtype.val_injective (act.coact_mem_range_map_val h)

/-- The coaction on the invariants is the restriction of the coaction on the algebra. -/
@[simp]
theorem map_val_coact (b : act.invariants) :
    letI := act.invariantsComoduleAlgebra h
    Algebra.TensorProduct.map act.invariants.val (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) b) = Comodule.coact (R := k) (C := H) (b : A) :=
  letI := Algebra.semiringToRing (A := H) k
  (congrArg _ (coact_ofInjective _ Subtype.val_injective (act.coact_mem_range_map_val h) b)).trans
    (map_coactOfInjective _ _ _ b)

end Semiring

section Equiv

variable [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [ComoduleAlgebra k H A]
  (act : ContinuousSemilinearAction k L A)
  (h : ∀ σ a, Comodule.coact (R := k) (C := H) (act.ρ σ a) =
    (act.toRepresentation σ).rTensor H (Comodule.coact (R := k) (C := H) a))

/-- **Galois descent of a comodule algebra.** If `L` acts on `A` by coinvariants, the descent
isomorphism `L ⊗[k] A₀ ≃ₐ[L] A` intertwines the base change of the coaction on the invariants `A₀`
with the coaction on `A`. -/
theorem coact_baseChangeEquiv [IsGalois k L] (hL : ∀ c : L, algebraMap L A c ∈ coinvariants k H A)
    (x : L ⊗[k] act.invariants) :
    letI := act.invariantsComoduleAlgebra h
    letI := baseChange L fun r ↦ (coinvariants k H act.invariants).algebraMap_mem r
    Comodule.coact (R := k) (C := H) (act.baseChangeEquiv x) =
      Algebra.TensorProduct.map (act.baseChangeEquiv.toAlgHom.restrictScalars k) (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) x) := by
  let := act.invariantsComoduleAlgebra h
  have he : act.baseChangeEquiv = act.isBaseChange_invariants_val.algEquiv :=
    AlgEquiv.coe_toAlgHom_injective <| Algebra.TensorProduct.ext' fun c b ↦ by simp
  rw [he]
  exact coact_algEquiv_of_isBaseChange _ hL act.invariants.val
    (fun b ↦ (act.map_val_coact h b).symm) act.isBaseChange_invariants_val x

end Equiv

variable [CommRing A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [ComoduleAlgebra k H A]
  (act : ContinuousSemilinearAction k L A)
  (h : ∀ σ a, Comodule.coact (R := k) (C := H) (act.ρ σ a) =
    (act.toRepresentation σ).rTensor H (Comodule.coact (R := k) (C := H) a))

/-- **Galois descent of torsors.** If `A` is a torsor over `L` and the continuous semilinear action
commutes with the coaction, then the algebra of invariants is a torsor over `k`. -/
theorem isTorsor_invariants [IsGalois k L] (hA : IsTorsor k H L A) :
    letI := act.invariantsComoduleAlgebra h
    IsTorsor k H k act.invariants := by
  let := act.invariantsComoduleAlgebra h
  have := hA.faithfullyFlat
  have := Module.FaithfullyFlat.lTensor_nontrivial L A L
  have : Nontrivial A := (TensorProduct.rid L A).symm.toEquiv.nontrivial
  exact ⟨fun r ↦ (coinvariants k H act.invariants).algebraMap_mem r, inferInstance,
    (galoisMap_bijective_iff_of_isBaseChange _ hA.algebraMap_mem act.invariants.val
      (fun b ↦ (act.map_val_coact h b).symm) act.isBaseChange_invariants_val).mp
      hA.bijective_galoisMap⟩

end TauCeti.ContinuousSemilinearAction
