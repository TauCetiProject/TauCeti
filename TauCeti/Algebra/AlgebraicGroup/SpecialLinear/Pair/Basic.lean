/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Det.Section

/-!
# Pairs of determinant-one two-by-two matrices

Let `R` be a commutative ring. The scheme `SL₂ × SL₂` of pairs of determinant-one matrices, which is
also the scheme of homomorphisms from the free group of rank two to `SL₂`, has coordinate ring
`𝒪(SL₂) ⊗ 𝒪(SL₂)`. This file describes that ring by its points: homomorphisms of `R`-algebras to `S`
are pairs `(A, B)` in `SL(2, S)`, naturally in `S`.

The group `GL₂` acts on pairs by simultaneous conjugation. A function `f` is invariant if, for every
`R`-algebra `S` in the universe of `R`, its value at a pair over `S` is unchanged by conjugation by
a matrix in `GL(2, S)`. Three invariant functions are the traces of `A`, of `B` and of `A B`. They
are the *trace coordinates*, and they define a homomorphism from the polynomial ring in three
variables to the ring of invariants.

## Main definitions

* `TauCeti.SL2PairCoord`: the coordinate ring of `SL₂ × SL₂`.
* `TauCeti.evalSL2Pair`: evaluation at a pair of matrices.
* `TauCeti.evalSL2PairEquiv`: homomorphisms out of the coordinate ring are pairs of matrices.
* `TauCeti.SL2PairCoord.fst`, `TauCeti.SL2PairCoord.snd`: the universal pair.
* `TauCeti.traceCoordinates`: the functions `tr A`, `tr B` and `tr (A B)`.
* `TauCeti.integralTraceMap`: substitution of the trace coordinates into polynomials.
* `TauCeti.gl2ConjugationInvariants`: the subalgebra of invariant functions.

## Main results

* `TauCeti.comp_evalSL2Pair`: naturality of evaluation in the value algebra.
* `TauCeti.evalSL2Pair_integralTraceMap`: the value of a polynomial in the trace coordinates.
* `TauCeti.range_integralTraceMap_le`: polynomials in the trace coordinates are invariant.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*, Ann. of Math.
  (2) 199 (2024), 301–443, Section 5.2 and Appendix 6.2.
-/

public section

open Matrix WithConv
open Matrix.SpecialLinearGroup (toGLExtension)
open scoped TensorProduct MatrixGroups

namespace TauCeti

universe u v w

variable (R : Type u) [CommRing R]

/-- The coordinate ring `𝒪(SL₂) ⊗ 𝒪(SL₂)` of the scheme of pairs of determinant-one two-by-two
matrices over `R`. -/
abbrev SL2PairCoord : Type u :=
  SpecialLinear.coordinateHopfAlgebra R 2 ⊗[R] SpecialLinear.coordinateHopfAlgebra R 2

/-! ### Evaluation at pairs of matrices -/

section Eval

variable {S : Type v} {T : Type w} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]

/-- Evaluation of functions on `SL₂ × SL₂` at a pair `(A, B)` of matrices over an `R`-algebra. -/
noncomputable def evalSL2Pair (A B : SL(2, S)) : SL2PairCoord R →ₐ[R] S :=
  Algebra.TensorProduct.productMap
    ((SpecialLinear.pointsMulEquiv (R := R) (A := S) 2).symm A).ofConv
    ((SpecialLinear.pointsMulEquiv (R := R) (A := S) 2).symm B).ofConv

/-- The value of `f ⊗ g` at `(A, B)` is the value of `f` at `A` times the value of `g` at `B`. -/
theorem evalSL2Pair_tmul (A B : SL(2, S)) (f g : SpecialLinear.coordinateHopfAlgebra R 2) :
    evalSL2Pair R A B (f ⊗ₜ g) =
      ((SpecialLinear.pointsMulEquiv (R := R) (A := S) 2).symm A).ofConv f *
        ((SpecialLinear.pointsMulEquiv (R := R) (A := S) 2).symm B).ofConv g := by
  rw [evalSL2Pair, Algebra.TensorProduct.productMap_apply_tmul]

namespace SL2PairCoord

/-- The first matrix of the universal pair. -/
noncomputable def fst : SL(2, SL2PairCoord R) :=
  SpecialLinear.pointsMulEquiv (R := R) (A := SL2PairCoord R) 2
    (toConv Algebra.TensorProduct.includeLeft)

/-- The second matrix of the universal pair. -/
noncomputable def snd : SL(2, SL2PairCoord R) :=
  SpecialLinear.pointsMulEquiv (R := R) (A := SL2PairCoord R) 2
    (toConv Algebra.TensorProduct.includeRight)

end SL2PairCoord

open SL2PairCoord

/-- Evaluation at `(A, B)` sends the first universal matrix to `A`. -/
@[simp]
theorem map_evalSL2Pair_fst (A B : SL(2, S)) :
    SpecialLinearGroup.map (evalSL2Pair R A B : SL2PairCoord R →+* S) (fst R) = A := by
  rw [fst, ← AlgHom.toRingHom_eq_coe, ← SpecialLinear.pointsMulEquiv_mapValue,
    AlgHom.mapValue_apply, ofConv_toConv, evalSL2Pair, Algebra.TensorProduct.productMap_left,
    toConv_ofConv, MulEquiv.apply_symm_apply]

/-- Evaluation at `(A, B)` sends the second universal matrix to `B`. -/
@[simp]
theorem map_evalSL2Pair_snd (A B : SL(2, S)) :
    SpecialLinearGroup.map (evalSL2Pair R A B : SL2PairCoord R →+* S) (snd R) = B := by
  rw [snd, ← AlgHom.toRingHom_eq_coe, ← SpecialLinear.pointsMulEquiv_mapValue,
    AlgHom.mapValue_apply, ofConv_toConv, evalSL2Pair, Algebra.TensorProduct.productMap_right,
    toConv_ofConv, MulEquiv.apply_symm_apply]

variable {R}

/-- Every homomorphism out of the coordinate ring is evaluation at the image of the universal
pair. -/
theorem evalSL2Pair_map_fst_map_snd (φ : SL2PairCoord R →ₐ[R] S) :
    evalSL2Pair R (SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (fst R))
      (SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (snd R)) = φ := by
  rw [evalSL2Pair, fst, snd, ← AlgHom.toRingHom_eq_coe, ← SpecialLinear.pointsMulEquiv_mapValue,
    ← SpecialLinear.pointsMulEquiv_mapValue, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    AlgHom.mapValue_apply, AlgHom.mapValue_apply]
  exact Algebra.TensorProduct.ext (by simp) (by simp)

variable (R S) in
/-- Homomorphisms of `R`-algebras from the coordinate ring of `SL₂ × SL₂` to `S` are pairs of
determinant-one matrices over `S`. -/
noncomputable def evalSL2PairEquiv : SL(2, S) × SL(2, S) ≃ (SL2PairCoord R →ₐ[R] S) where
  toFun p := evalSL2Pair R p.1 p.2
  invFun φ := (SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (fst R),
    SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (snd R))
  left_inv p := Prod.ext (map_evalSL2Pair_fst R p.1 p.2) (map_evalSL2Pair_snd R p.1 p.2)
  right_inv φ := evalSL2Pair_map_fst_map_snd φ

@[simp]
theorem evalSL2PairEquiv_apply (p : SL(2, S) × SL(2, S)) :
    evalSL2PairEquiv R S p = evalSL2Pair R p.1 p.2 :=
  (rfl)

@[simp]
theorem evalSL2PairEquiv_symm_apply (φ : SL2PairCoord R →ₐ[R] S) :
    (evalSL2PairEquiv R S).symm φ = (SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (fst R),
      SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (snd R)) :=
  (rfl)

/-- Homomorphisms out of the coordinate ring agree as soon as they agree on the universal pair. -/
theorem SL2PairCoord.algHom_ext {φ ψ : SL2PairCoord R →ₐ[R] S}
    (h₁ : SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (fst R) =
      SpecialLinearGroup.map (ψ : SL2PairCoord R →+* S) (fst R))
    (h₂ : SpecialLinearGroup.map (φ : SL2PairCoord R →+* S) (snd R) =
      SpecialLinearGroup.map (ψ : SL2PairCoord R →+* S) (snd R)) : φ = ψ :=
  (evalSL2PairEquiv R S).symm.injective (Prod.ext h₁ h₂)

/-- Evaluation at a pair is natural in the value algebra. -/
theorem comp_evalSL2Pair (φ : S →ₐ[R] T) (A B : SL(2, S)) :
    φ.comp (evalSL2Pair R A B) =
      evalSL2Pair R (SpecialLinearGroup.map (φ : S →+* T) A)
        (SpecialLinearGroup.map (φ : S →+* T) B) := by
  rw [evalSL2Pair, Algebra.TensorProduct.comp_productMap, evalSL2Pair, ← AlgHom.toRingHom_eq_coe,
    ← SpecialLinear.mapValue_pointsMulEquiv_symm_apply,
    ← SpecialLinear.mapValue_pointsMulEquiv_symm_apply, AlgHom.mapValue_apply,
    AlgHom.mapValue_apply]

/-- Evaluation at a pair is natural in the value algebra, on functions. -/
theorem evalSL2Pair_map (φ : S →ₐ[R] T) (A B : SL(2, S)) (f : SL2PairCoord R) :
    evalSL2Pair R (SpecialLinearGroup.map (φ : S →+* T) A)
      (SpecialLinearGroup.map (φ : S →+* T) B) f = φ (evalSL2Pair R A B f) := by
  rw [← comp_evalSL2Pair, AlgHom.comp_apply]

variable (R) in
/-- Evaluation at the universal pair is the identity. -/
@[simp]
theorem evalSL2Pair_fst_snd : evalSL2Pair R (fst R) (snd R) = AlgHom.id R (SL2PairCoord R) := by
  simpa using evalSL2Pair_map_fst_map_snd (AlgHom.id R (SL2PairCoord R))

end Eval

/-! ### Trace coordinates -/

open SL2PairCoord

/-- The trace coordinates on `SL₂ × SL₂`: the functions `tr A`, `tr B` and `tr (A B)`. -/
noncomputable def traceCoordinates : Fin 3 → SL2PairCoord R :=
  ![(fst R : Matrix (Fin 2) (Fin 2) _).trace, (snd R : Matrix (Fin 2) (Fin 2) _).trace,
    ((fst R * snd R : SL(2, SL2PairCoord R)) : Matrix (Fin 2) (Fin 2) _).trace]

/-- Substitution of `tr A`, `tr B` and `tr (A B)` for the variables of a polynomial with
coefficients in `R`. -/
noncomputable def integralTraceMap : MvPolynomial (Fin 3) R →ₐ[R] SL2PairCoord R :=
  MvPolynomial.aeval (traceCoordinates R)

@[simp]
theorem integralTraceMap_X (i : Fin 3) :
    integralTraceMap R (MvPolynomial.X i) = traceCoordinates R i :=
  MvPolynomial.aeval_X _ i

variable {R}

section

variable {S : Type v} [CommRing S] [Algebra R S]

/-- The values of the trace coordinates at a pair `(A, B)` are `tr A`, `tr B` and `tr (A B)`. -/
theorem evalSL2Pair_comp_traceCoordinates (A B : SL(2, S)) :
    evalSL2Pair R A B ∘ traceCoordinates R = ![(A : Matrix (Fin 2) (Fin 2) S).trace,
      (B : Matrix (Fin 2) (Fin 2) S).trace,
      ((A : Matrix (Fin 2) (Fin 2) S) * (B : Matrix (Fin 2) (Fin 2) S)).trace] := by
  have key (X : SL(2, SL2PairCoord R)) :
      evalSL2Pair R A B (X : Matrix (Fin 2) (Fin 2) _).trace = (SpecialLinearGroup.map
        (evalSL2Pair R A B : SL2PairCoord R →+* S) X : Matrix (Fin 2) (Fin 2) S).trace :=
    AddMonoidHom.map_trace (evalSL2Pair R A B) _
  rw [← SpecialLinearGroup.coe_mul]
  funext i
  fin_cases i <;> simp [traceCoordinates, key, -SpecialLinearGroup.coe_mul]

@[simp]
theorem evalSL2Pair_traceCoordinates_zero (A B : SL(2, S)) :
    evalSL2Pair R A B (traceCoordinates R 0) = (A : Matrix (Fin 2) (Fin 2) S).trace :=
  congrFun (evalSL2Pair_comp_traceCoordinates A B) 0

@[simp]
theorem evalSL2Pair_traceCoordinates_one (A B : SL(2, S)) :
    evalSL2Pair R A B (traceCoordinates R 1) = (B : Matrix (Fin 2) (Fin 2) S).trace :=
  congrFun (evalSL2Pair_comp_traceCoordinates A B) 1

@[simp]
theorem evalSL2Pair_traceCoordinates_two (A B : SL(2, S)) :
    evalSL2Pair R A B (traceCoordinates R 2) =
      ((A : Matrix (Fin 2) (Fin 2) S) * (B : Matrix (Fin 2) (Fin 2) S)).trace :=
  congrFun (evalSL2Pair_comp_traceCoordinates A B) 2

/-- The value at a pair `(A, B)` of a polynomial in the trace coordinates is the value of the
polynomial at `(tr A, tr B, tr (A B))`. -/
@[simp]
theorem evalSL2Pair_integralTraceMap (A B : SL(2, S)) (p : MvPolynomial (Fin 3) R) :
    evalSL2Pair R A B (integralTraceMap R p) =
      MvPolynomial.aeval ![(A : Matrix (Fin 2) (Fin 2) S).trace,
        (B : Matrix (Fin 2) (Fin 2) S).trace,
        ((A : Matrix (Fin 2) (Fin 2) S) * (B : Matrix (Fin 2) (Fin 2) S)).trace] p := by
  rw [integralTraceMap, ← evalSL2Pair_comp_traceCoordinates (R := R),
    MvPolynomial.comp_aeval_apply, Function.comp_def]

end

/-! ### Invariant functions -/

/-- A function on `SL₂ × SL₂` is invariant under simultaneous conjugation by `GL₂` if, over every
`R`-algebra `S` in the universe of `R`, its values at `(A, B)` and at `(P A P⁻¹, P B P⁻¹)` agree for
all `P` in `GL(2, S)`. The theorem `IsGL2ConjugationInvariant.evalSL2Pair_conjAct` extends this to
`R`-algebras in every universe. -/
def IsGL2ConjugationInvariant (f : SL2PairCoord R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (P : GL (Fin 2) S) (A B : SL(2, S)),
    evalSL2Pair R ((toGLExtension (Fin 2) S).conjAct P A)
      ((toGLExtension (Fin 2) S).conjAct P B) f = evalSL2Pair R A B f

/-- The defining property of invariant functions: equal values at conjugate pairs. -/
theorem isGL2ConjugationInvariant_iff {f : SL2PairCoord R} :
    IsGL2ConjugationInvariant f ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] (P : GL (Fin 2) S) (A B : SL(2, S)),
        evalSL2Pair R ((toGLExtension (Fin 2) S).conjAct P A)
          ((toGLExtension (Fin 2) S).conjAct P B) f = evalSL2Pair R A B f :=
  Iff.rfl

variable (R) in
/-- The functions on `SL₂ × SL₂` invariant under simultaneous conjugation by `GL₂`, as a subalgebra
of the coordinate ring. -/
def gl2ConjugationInvariants : Subalgebra R (SL2PairCoord R) where
  carrier := {f | IsGL2ConjugationInvariant f}
  mul_mem' hf hg S _ _ P A B := by rw [map_mul, map_mul, hf S P A B, hg S P A B]
  add_mem' hf hg S _ _ P A B := by rw [map_add, map_add, hf S P A B, hg S P A B]
  algebraMap_mem' r S _ _ P A B := by rw [AlgHom.commutes, AlgHom.commutes]

@[simp]
theorem mem_gl2ConjugationInvariants {f : SL2PairCoord R} :
    f ∈ gl2ConjugationInvariants R ↔ IsGL2ConjugationInvariant f :=
  Iff.rfl

/-- The trace coordinates do not change when a pair is conjugated. -/
theorem evalSL2Pair_conjAct_integralTraceMap {S : Type v} [CommRing S] [Algebra R S]
    (P : GL (Fin 2) S) (A B : SL(2, S)) (p : MvPolynomial (Fin 3) R) :
    evalSL2Pair R ((toGLExtension (Fin 2) S).conjAct P A)
      ((toGLExtension (Fin 2) S).conjAct P B) (integralTraceMap R p) =
      evalSL2Pair R A B (integralTraceMap R p) := by
  rw [evalSL2Pair_integralTraceMap, evalSL2Pair_integralTraceMap,
    ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, ← map_mul,
    SpecialLinearGroup.trace_toGLExtension_conjAct, SpecialLinearGroup.trace_toGLExtension_conjAct,
    SpecialLinearGroup.trace_toGLExtension_conjAct]

/-- Polynomials in the trace coordinates are invariant. -/
theorem isGL2ConjugationInvariant_integralTraceMap (p : MvPolynomial (Fin 3) R) :
    IsGL2ConjugationInvariant (integralTraceMap R p) :=
  fun _ _ _ P A B ↦ evalSL2Pair_conjAct_integralTraceMap P A B p

/-- Polynomials in the trace coordinates are invariant, as an inclusion of subalgebras. -/
theorem range_integralTraceMap_le :
    (integralTraceMap R).range ≤ gl2ConjugationInvariants R := by
  rintro _ ⟨p, rfl⟩
  exact isGL2ConjugationInvariant_integralTraceMap p

end TauCeti
