/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pair.TraceCoordinates
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Base change of trace coordinates

Let `R → K` be a homomorphism of commutative rings. The coordinate ring of `SL₂ × SL₂` over `K` is
the base change of the one over `R`, and this identification carries trace coordinates to trace
coordinates. Since the ring of functions invariant under simultaneous conjugation is a polynomial
ring in the trace coordinates over every base, its formation commutes with *every* base change, with
no flatness hypothesis on `R → K`.

## Main definitions

* `TauCeti.SL2PairCoord.baseChangeEquiv`: the isomorphism `K ⊗ 𝒪(SL₂ × SL₂) ≃ 𝒪(SL₂ × SL₂)` from
  the base change of the coordinate ring over `R` to the coordinate ring over `K`.
* `TauCeti.gl2ConjugationInvariantsBaseChangeEquiv`: the induced isomorphism on invariant functions.

## Main results

* `TauCeti.evalSL2Pair_baseChangeEquiv_tmul`: base change does not affect values at pairs.
* `TauCeti.SL2PairCoord.baseChangeEquiv_tmul_integralTraceMap`: base change is compatible
  with substitution of the trace coordinates.
* `TauCeti.coe_gl2ConjugationInvariantsBaseChangeEquiv_tmul`: the isomorphism on invariant functions
  is the restriction of the one on all functions.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*, Ann. of Math.
  (2) 199 (2024), 301–443, Section 5.2.
-/

public section

open Matrix
open scoped TensorProduct MatrixGroups

namespace TauCeti

universe u v w

variable (R : Type u) [CommRing R] (K : Type v) [CommRing K] [Algebra R K]

open SL2PairCoord

namespace SL2PairCoord

/-- Restriction of scalars makes the coordinate ring over `K` an algebra over `R`, compatibly with
its `K`-algebra structure. -/
private theorem isScalarTower_compHom :
    letI : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
    IsScalarTower R K (SL2PairCoord K) :=
  letI : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
  ⟨fun r k x ↦ by
    rw [Algebra.smul_def r k, mul_smul]
    rfl⟩

/-- The homomorphism of `K`-algebras from the base change of the coordinate ring over `R` to the
coordinate ring over `K` that corresponds to the universal pair over `K`. -/
private noncomputable def ofBaseChange : K ⊗[R] SL2PairCoord R →ₐ[K] SL2PairCoord K :=
  letI : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
  haveI := isScalarTower_compHom R K
  Algebra.TensorProduct.lift (Algebra.ofId K _) (evalSL2Pair R (fst K) (snd K))
    fun _ _ ↦ .all _ _

private theorem ofBaseChange_one_tmul (f : SL2PairCoord R) :
    letI : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
    ofBaseChange R K (1 ⊗ₜ f) = evalSL2Pair R (fst K) (snd K) f := by
  simp only [ofBaseChange, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

variable {R K} in
/-- Evaluation at a pair over a `K`-algebra, on the base change of the coordinate ring. -/
private theorem evalSL2Pair_ofBaseChange_tmul {S : Type w} [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower R K S] (A B : SL(2, S)) (a : K) (f : SL2PairCoord R) :
    evalSL2Pair K A B (ofBaseChange R K (a ⊗ₜ f)) = a • evalSL2Pair R A B f := by
  let : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
  let φ : SL2PairCoord K →ₐ[R] S :=
    { (evalSL2Pair K A B : SL2PairCoord K →+* S) with
      commutes' := fun r ↦ ((evalSL2Pair K A B).commutes (algebraMap R K r)).trans
        (IsScalarTower.algebraMap_apply R K S r).symm }
  have h := evalSL2Pair_map φ (fst K) (snd K) f
  have h₁ : SpecialLinearGroup.map (φ : SL2PairCoord K →+* S) (fst K) = A :=
    map_evalSL2Pair_fst K A B
  have h₂ : SpecialLinearGroup.map (φ : SL2PairCoord K →+* S) (snd K) = B :=
    map_evalSL2Pair_snd K A B
  rw [h₁, h₂, ← ofBaseChange_one_tmul] at h
  rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h]
  simp only [smul_eq_mul, mul_one]
  rfl

section ToAlgebra

variable {T : Type w} [CommRing T] [Algebra R T] [Algebra K T]
  (ι : SL2PairCoord R →ₐ[R] T)

/-- A homomorphism `ι` of `R`-algebras from the coordinate ring over `R` to a `K`-algebra induces a
homomorphism of `K`-algebras from the coordinate ring over `K`, through the image of the universal
pair. -/
private noncomputable def extend : SL2PairCoord K →ₐ[K] T :=
  evalSL2Pair K (SpecialLinearGroup.map (ι : SL2PairCoord R →+* T) (fst R))
    (SpecialLinearGroup.map (ι : SL2PairCoord R →+* T) (snd R))

private theorem extend_comp_ofBaseChange [IsScalarTower R K T]
    (χ : K ⊗[R] SL2PairCoord R →ₐ[K] T) :
    (extend R K ((χ.restrictScalars R).comp Algebra.TensorProduct.includeRight)).comp
      (ofBaseChange R K) = χ := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun f ↦ ?_)
  change extend R K _ (ofBaseChange R K (1 ⊗ₜ f)) = χ (1 ⊗ₜ f)
  rw [extend, evalSL2Pair_ofBaseChange_tmul, one_smul, evalSL2Pair_map_fst_map_snd]
  rfl

private theorem comp_extend (φ : T →ₐ[K] SL2PairCoord K)
    (h : ∀ f, φ (ι f) = ofBaseChange R K (1 ⊗ₜ f)) : φ.comp (extend R K ι) = AlgHom.id K _ := by
  let : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
  have h' (A : SL(2, SL2PairCoord R)) :
      SpecialLinearGroup.map (φ : T →+* SL2PairCoord K)
          (SpecialLinearGroup.map (ι : SL2PairCoord R →+* T) A) =
        SpecialLinearGroup.map (evalSL2Pair R (fst K) (snd K) : _ →+* SL2PairCoord K) A :=
    Subtype.ext <| Matrix.ext fun i j ↦ (h (A i j)).trans (ofBaseChange_one_tmul R K (A i j))
  rw [extend, comp_evalSL2Pair, h', h', map_evalSL2Pair_fst, map_evalSL2Pair_snd,
    evalSL2Pair_fst_snd]

end ToAlgebra

/-- The coordinate ring of `SL₂ × SL₂` over `K` is the base change of the one over `R`. -/
noncomputable def baseChangeEquiv : K ⊗[R] SL2PairCoord R ≃ₐ[K] SL2PairCoord K :=
  AlgEquiv.ofAlgHom (ofBaseChange R K) (extend R K (T := K ⊗[R] SL2PairCoord R) _)
    (comp_extend R K (T := K ⊗[R] SL2PairCoord R) _ _ fun _ ↦ rfl)
    (extend_comp_ofBaseChange R K (T := K ⊗[R] SL2PairCoord R) (AlgHom.id K _))

end SL2PairCoord

variable {R K}

/-- Base change does not affect the values of functions at pairs: over a `K`-algebra `S`, the value
of the base change of `a ⊗ f` at a pair is `a` times the value of `f`. -/
@[simp]
theorem evalSL2Pair_baseChangeEquiv_tmul {S : Type w} [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower R K S] (A B : SL(2, S)) (a : K) (f : SL2PairCoord R) :
    evalSL2Pair K A B (baseChangeEquiv R K (a ⊗ₜ f)) = a • evalSL2Pair R A B f :=
  evalSL2Pair_ofBaseChange_tmul A B a f

/-- Base change carries a polynomial in the trace coordinates over `R` to the polynomial over `K`
with the image coefficients. -/
theorem SL2PairCoord.baseChangeEquiv_tmul_integralTraceMap (a : K) (p : MvPolynomial (Fin 3) R) :
    baseChangeEquiv R K (a ⊗ₜ integralTraceMap R p) =
      a • integralTraceMap K (p.map (algebraMap R K)) := by
  let : Algebra R (SL2PairCoord K) := Algebra.compHom _ (algebraMap R K)
  have : IsScalarTower R K (SL2PairCoord K) := isScalarTower_compHom R K
  have h := evalSL2Pair_baseChangeEquiv_tmul (fst K) (snd K) a (integralTraceMap R p)
  rw [evalSL2Pair_fst_snd, AlgHom.id_apply, evalSL2Pair_integralTraceMap] at h
  have h' := evalSL2Pair_integralTraceMap (fst K) (snd K) (p.map (algebraMap R K))
  rw [evalSL2Pair_fst_snd, AlgHom.id_apply, MvPolynomial.aeval_map_algebraMap] at h'
  rw [h, h']

/-- Base change carries the trace coordinates over `R` to the trace coordinates over `K`. -/
@[simp]
theorem SL2PairCoord.baseChangeEquiv_one_tmul_traceCoordinates (i : Fin 3) :
    baseChangeEquiv R K (1 ⊗ₜ traceCoordinates R i) = traceCoordinates K i := by
  simpa using baseChangeEquiv_tmul_integralTraceMap (K := K) 1 (.X i : MvPolynomial (Fin 3) R)

variable (R K) in
/-- The formation of the ring of functions on `SL₂ × SL₂` invariant under simultaneous conjugation
by `GL₂` commutes with every base change. -/
noncomputable def gl2ConjugationInvariantsBaseChangeEquiv :
    K ⊗[R] gl2ConjugationInvariants R ≃ₐ[K] gl2ConjugationInvariants K :=
  ((Algebra.TensorProduct.congr .refl (traceCoordinateEquiv R).symm).trans
    (MvPolynomial.algebraTensorAlgEquiv R K)).trans (traceCoordinateEquiv K)

/-- The base-change isomorphism for invariant functions carries polynomials in the trace coordinates
to polynomials in the trace coordinates. -/
theorem gl2ConjugationInvariantsBaseChangeEquiv_tmul_traceCoordinateEquiv (a : K)
    (p : MvPolynomial (Fin 3) R) :
    gl2ConjugationInvariantsBaseChangeEquiv R K (a ⊗ₜ traceCoordinateEquiv R p) =
      a • traceCoordinateEquiv K (p.map (algebraMap R K)) := by
  simp [gl2ConjugationInvariantsBaseChangeEquiv]

/-- The base-change isomorphism for invariant functions is the restriction of the base-change
isomorphism for all functions. -/
@[simp]
theorem coe_gl2ConjugationInvariantsBaseChangeEquiv_tmul (a : K) (f : gl2ConjugationInvariants R) :
    (gl2ConjugationInvariantsBaseChangeEquiv R K (a ⊗ₜ f) : SL2PairCoord K) =
      baseChangeEquiv R K (a ⊗ₜ (f : SL2PairCoord R)) := by
  obtain ⟨p, rfl⟩ := (traceCoordinateEquiv R).surjective f
  rw [gl2ConjugationInvariantsBaseChangeEquiv_tmul_traceCoordinateEquiv,
    coe_traceCoordinateEquiv_apply, baseChangeEquiv_tmul_integralTraceMap, Subalgebra.coe_smul,
    coe_traceCoordinateEquiv_apply]

end TauCeti
