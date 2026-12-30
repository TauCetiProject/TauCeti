/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.Character.OfGL
public import TauCeti.RingTheory.Pseudocharacter.Basic
import TauCeti.Algebra.MonoidAlgebra.CyclicLinearForm
import TauCeti.RingTheory.Pseudocharacter.Reconstruction
import TauCeti.RingTheory.TraceFunctional.Realization
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimple realization from all trace identities

Over an algebraically closed field of characteristic zero, every function on a group satisfying
all polynomial identities among traces of homomorphisms to `GL n k`, for any finite index type
`n`, is the character of a semisimple representation on `n → k`. Empty index types are allowed.
The hypothesis requires every polynomial trace identity, which formally includes the
pseudocharacter relations. By the Taylor–Rouquier theorem these relations imply all the others: a
pseudocharacter on `k[G]` is the trace of a homomorphism to `GL n k`, so it satisfies every trace
identity and is also the character of a semisimple representation.

The proof extends the function to the group algebra and quotients by the trace-pairing kernel.
Evaluation minors bound the dimension of this quotient. Integral Newton polynomials detect
square-zero elements and give natural multiplicities on idempotents. A Wedderburn decomposition
then realizes the trace, and semisimplification supplies native representation semisimplicity.

## Main results

* `TauCeti.exists_isSemisimpleRepresentation_character_eq_of_trace_identities` gives a native
  semisimple representation on `n → k` with the prescribed character.
* `TauCeti.exists_gl_trace_eq_of_trace_identities` gives the corresponding homomorphism to
  `GL n k`, using the same finite index type as the trace identities hypothesis.
* `TauCeti.IsPseudocharacter.exists_gl_trace_eq` gives this homomorphism for a pseudocharacter on
  the group algebra.

## Provenance

The reconstruction adapts `New.exists_rep_of_trace_identities`, `New.linearExtension`,
`New.eval_linearExtension_eq_zero` in
`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).
The trace radical and quotient trace use `LinearMap.traceRadical` and `LinearMap.quotientTrace`.
The native semisimplification interface is new here.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), Theorem 1.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571–586. https://www.math.ucla.edu/~rouquier/papers.html
-/

public section

noncomputable section

open Matrix Submodule Fintype Set Algebra Pi Units LinearMap Ideal.Quotient MvPolynomial
open MonoidAlgebra Module
open scoped MonoidAlgebra

namespace TauCeti

variable {k G n : Type*}

section

variable [CommSemiring k] [Monoid G] [Fintype n] [DecidableEq n]

/-- If `T : G → k` obeys every polynomial identity among traces of homomorphisms `G →* GL n k`, then
its linear extension to `k[G]` obeys every polynomial identity among traces of algebra maps
`k[G] →ₐ[k] Matrix n n k`. -/
private lemma eval_linearExtension_eq_zero {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0)
    (B : MvPolynomial k[G] k)
    (hB : ∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) :
    eval ((MonoidAlgebra.basis G k).constr k T) B = 0 := by
  let S : k[G] →ₗ[k] MvPolynomial G k := (MonoidAlgebra.basis G k).constr k X
  have hS (f : G → k) : (aeval f).toLinearMap ∘ₗ S = (MonoidAlgebra.basis G k).constr k f :=
    (MonoidAlgebra.basis G k).ext fun g ↦ by simp [S]
  have hρ (ρ : G →* GL n k) :
      (aeval fun g ↦ (ρ g).val.trace).toLinearMap ∘ₗ S =
        traceLinearMap n k k ∘ₗ
          (MonoidAlgebra.lift k (Matrix n n k) G
            ((Units.coeHom (Matrix n n k)).comp ρ)).toLinearMap := by
    rw [hS, ← basis_constr_trace]
    simp
  have hcomp (f : G → k) :
      eval ((aeval f).toLinearMap ∘ₗ S) B = eval f (aeval S B) := by
    simpa only [LinearMap.coe_comp, Function.comp_def, AlgHom.toLinearMap_apply,
      aeval_eq_eval] using (comp_aeval_apply S (aeval f) B).symm
  rw [← hS, hcomp]
  refine h_identities _ fun ρ ↦ ?_
  rw [← hcomp, hρ]
  simpa only [LinearMap.coe_comp, Function.comp_def, AlgHom.toLinearMap_apply,
    traceLinearMap_apply] using hB (MonoidAlgebra.lift k (Matrix n n k) G
      ((Units.coeHom (Matrix n n k)).comp ρ))

end

variable [Field k] [Group G] [Fintype n] [DecidableEq n]

private lemma exists_matrix_trace [IsAlgClosed k] [CharZero k] {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ r : G →* GL n k, ∀ g, (r g).val.trace = T g := by
  obtain ⟨φ, hφ⟩ :=
    ((MonoidAlgebra.basis G k).constr k T).exists_algHom_trace_eq_of_trace_identities
      (eval_linearExtension_eq_zero h_identities)
  let r := MonoidHom.toHomUnits (φ.toMonoidHom.comp (MonoidAlgebra.of k G))
  refine ⟨r, fun g ↦ ?_⟩
  simpa [r] using hφ (MonoidAlgebra.of k G g)

/-- A function satisfying every polynomial identity among traces of homomorphisms to `GL n k`
is the character of a semisimple representation on `n → k`. The finite type `n` may be empty. -/
theorem exists_isSemisimpleRepresentation_character_eq_of_trace_identities
    [IsAlgClosed k] [CharZero k] {T : G → k}
    (h : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ ρ : Representation k G (n → k), ρ.IsSemisimpleRepresentation ∧ ρ.character = T := by
  classical
  obtain ⟨r, hr⟩ := exists_matrix_trace h
  let ρ := Representation.ofGL r
  have hchar : ρ.character = T := by
    ext g
    simpa only [ρ, Representation.character_ofGL_apply] using hr g
  let σ := ρ.semisimplification
  let e : TauCeti.semisimplification k[G] ρ.asModule ≃ₗ[k] (n → k) :=
    LinearEquiv.ofFinrankEq _ _ ρ.finrank_semisimplification
  let σ' : Representation k G (n → k) := (e.conjAlgEquiv k).toMonoidHom.comp σ
  have he : σ.Equiv σ' := .mk e fun g ↦ by
    ext v
    simp [σ', LinearEquiv.conjAlgEquiv_apply]
  refine ⟨σ', he.toIntertwiningMap.isSemisimpleRepresentation_of_surjective
    he.toLinearEquiv.surjective, ?_⟩
  simpa only [← Representation.char_iso he, σ, ρ.char_semisimplification] using hchar

/-- Matrix form of semisimple realization from all polynomial trace identities. Semisimplicity
is expressed using the associated native representation on `n → k`, for any finite type `n`. -/
theorem exists_gl_trace_eq_of_trace_identities [IsAlgClosed k] [CharZero k] {T : G → k}
    (h : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ r : G →* GL n k,
      (Representation.ofGL r).IsSemisimpleRepresentation ∧ ∀ g, (r g).val.trace = T g := by
  classical
  obtain ⟨ρ, hρ, hchar⟩ := exists_isSemisimpleRepresentation_character_eq_of_trace_identities h
  let r : G →* GL n k :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.asGroupHom
  exact ⟨r, ρ.ofGL_mapEquiv_toMatrix_asGroupHom ▸ hρ,
    fun g ↦ (ρ.trace_toLin_symm_asGroupHom g).trans (congrFun hchar g)⟩

/-- **The Taylor–Rouquier theorem for groups.** Over an algebraically closed field `k` of
characteristic zero, each pseudocharacter on `k[G]` is the trace of a semisimple homomorphism from
`G` to `GL n k`, where the size of `n` is the dimension. -/
theorem IsPseudocharacter.exists_gl_trace_eq [IsAlgClosed k] [CharZero k] {T : k[G] →ₗ[k] k}
    (hT : IsPseudocharacter T (Fintype.card n)) :
    ∃ r : G →* GL n k, (Representation.ofGL r).IsSemisimpleRepresentation ∧
      ∀ g, (r g).val.trace = T (single g 1) := by
  obtain ⟨φ, hφ⟩ := hT.exists_algHom_trace_eq
  -- As `T` is a trace, it satisfies all trace identities.
  refine exists_gl_trace_eq_of_trace_identities fun B hB ↦ ?_
  simpa [hφ] using hB (MonoidHom.toHomUnits (φ.toMonoidHom.comp (MonoidAlgebra.of k G)))

end TauCeti
