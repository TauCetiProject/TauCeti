/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Algebra.Unitization.Trace
public import TauCeti.Algebra.Group.Action.Basic
public import TauCeti.Algebra.Jordan.Derivation
public import TauCeti.Algebra.Jordan.Peirce
public import TauCeti.Algebra.Lie.Derivation.Trace
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The Jordan trace form

The bilinear form `TauCeti.Jordan.traceForm R a b = tr(L_{a * b})` is symmetric and associative
on a commutative Jordan algebra when `2` is invertible. Every derivation is skew for this form.
The trace functional here is unnormalized: on a finite free unital algebra it takes the unit
to the dimension, rather than the Jordan rank. Positive definiteness of the full trace
form is treated in `TauCeti.Algebra.Jordan.Euclidean`.

The construction and statements are adapted from `EuclideanJordan/TraceForm.lean` in
Bryan Ehrlich's euclidean-jordan at revision a83407e4dbf73c77c31a2291c02f20b37a5ebbaf.
We use the existing inner derivation theorem to prove associativity: `tr(L_{D a}) = 0`,
applied to `D = [L_c, L_a]`, identifies the two bracketings. This replaces the source's
quadrilinear expansion. Finite dimensionality is unnecessary because Mathlib's trace is total
and vanishes when the module has no finite basis.

For an algebra free over its scalars, `traceForm_inr_inr` restricts the trace form
of the unitization to the original algebra.

For an idempotent in a finite free Jordan algebra over a domain with two invertible,
`mulTrace_eq_finrank_peirceSpace` computes its multiplication trace from the ranks of
the Peirce spaces. If the domain is linearly ordered, `one_le_mulTrace_of_isIdempotentElem`
bounds this trace below by one for every nonzero idempotent.

The Peirce trace computation and the bound for nonzero idempotents have a formal
precedent in `one_le_jtr_of_idem` in Bryan Ehrlich's
[euclidean-jordan](https://github.com/ehrlich-b/euclidean-jordan) (Apache-2.0).
-/

noncomputable section

public section

namespace TauCeti

namespace Jordan

variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The unnormalized trace functional `a ↦ tr(L_a)` of a non-associative algebra. -/
def mulTrace : A →ₗ[R] R := (LinearMap.trace R A).comp (LinearMap.mul R A)

@[simp]
theorem mulTrace_apply (a : A) : mulTrace R a = LinearMap.trace R A (LinearMap.mulLeft R a) :=
  (rfl)

/-- The unnormalized Jordan trace form `(a, b) ↦ tr(L_{a * b})`. -/
def traceForm : A →ₗ[R] A →ₗ[R] R :=
  (LinearMap.mul R A).compr₂ (mulTrace R)

@[simp]
theorem traceForm_apply (a b : A) : traceForm R a b = mulTrace R (a * b) := (rfl)

/-- The trace form on the unitization of a free algebra restricts to its trace form. -/
@[simp high]
theorem traceForm_inr_inr [Module.Free R A] (x y : A) :
    traceForm R (x : Unitization R A) y = traceForm R x y := by
  simp only [traceForm_apply, ← Unitization.inr_mul, mulTrace_apply, Unitization.trace_mulLeft_inr]

/-- Every derivation is skew for the trace form, by the Leibniz rule and cyclicity of trace. -/
theorem traceForm_derivation (D : derivationLieAlgebra R A) (a b : A) :
    traceForm R ((D : Module.End R A) a) b +
      traceForm R a ((D : Module.End R A) b) = 0 := by
  rw [traceForm_apply, traceForm_apply, ← map_add, ← derivationLieAlgebra.leibniz]
  exact derivationLieAlgebra.trace_mulLeft_apply_eq_zero D (a * b)

section Commutative

variable {J : Type*} [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] [IsScalarTower R J J]

/-- The Jordan trace form is symmetric. -/
theorem traceForm_comm (a b : J) : traceForm R a b = traceForm R b a := by
  simp only [traceForm_apply, mul_comm]

variable [IsCommJordan J] [Invertible (2 : R)]

/-- The trace functional is associative, since inner derivations have trace-zero values. -/
theorem mulTrace_assoc (a b c : J) : mulTrace R ((a * b) * c) = mulTrace R (a * (b * c)) := by
  have h := derivationLieAlgebra.trace_mulLeft_apply_eq_zero (jordanInnerDerivation R c a) b
  rw [← mulTrace_apply] at h
  rw [jordanInnerDerivation_apply, map_sub, mul_comm c (a * b), mul_comm c b] at h
  exact sub_eq_zero.mp h

/-- The Jordan trace form is associative: left multiplication is self-adjoint for it. -/
theorem traceForm_assoc (a b c : J) : traceForm R (a * b) c = traceForm R b (a * c) := by
  simp only [traceForm_apply]
  rw [mul_comm a b, mulTrace_assoc]

end Commutative

section Idempotent

open Module

attribute [local instance] IsScalarTower.of_commMagma

/-- For a finite free Jordan algebra over a domain in which two is invertible, the trace
of multiplication by an idempotent is the rank of its Peirce one-space plus half the
rank of its half-space. -/
theorem mulTrace_eq_finrank_peirceSpace (K : Type*) [CommRing K] [IsDomain K]
    [Invertible (2 : K)] {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [Module.Free K J] {p : J}
    (hp : IsIdempotentElem p) :
    mulTrace K p = (finrank K (peirceSpace K p 1) : K) +
      ⅟(2 : K) * (finrank K (peirceSpace K p ⅟(2 : K)) : K) := by
  have htr (i : Fin 3) : LinearMap.trace K J (peirceProjections K p i) =
      (finrank K (peirceSpaces K p i) : K) := by
    have h := isProj_peirceProjections (R := K) hp.eq i
    rw [TauCeti.LinearMap.trace_eq_mul_finrank_range (a := 1)
      (h.isIdempotentElem.eq.trans (one_smul K _).symm), one_mul, h.range]
  have h₁ := htr 0
  have hhalf := htr 1
  rw [peirceProjections_zero, peirceSpaces_zero] at h₁
  rw [peirceProjections_one, peirceSpaces_one] at hhalf
  simp only [mulTrace_apply, mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf, map_add, map_smul,
    smul_eq_mul, h₁, hhalf]

/-- In a finite free Jordan algebra over a linearly ordered domain with two invertible,
a nonzero idempotent has multiplication trace at least one, even without formal reality. -/
theorem one_le_mulTrace_of_isIdempotentElem (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Invertible (2 : K)] {J : Type*} [NonUnitalNonAssocCommRing J]
    [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [Module.Free K J]
    {p : J} (hp : IsIdempotentElem p) (hne : p ≠ 0) : 1 ≤ mulTrace K p := by
  have : Module.Finite K (peirceSpace K p 1) := by
    rw [← range_peirceOne hp.eq]
    infer_instance
  have hdim : 1 ≤ finrank K (peirceSpace K p 1) :=
    Submodule.one_le_finrank_iff.mpr <| (Submodule.ne_bot_iff _).mpr
      ⟨p, by simp [hp.eq], hne⟩
  rw [mulTrace_eq_finrank_peirceSpace K hp]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (invOf_nonneg.mpr zero_le_two) (Nat.cast_nonneg _))
  exact_mod_cast hdim

end Idempotent

end Jordan

end TauCeti
