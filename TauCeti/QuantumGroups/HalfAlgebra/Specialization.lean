/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.GramMatrix
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

/-!
# Specialization of the Cartan half algebra

The multidegree word spans at nonzero Cartan parameters in arbitrary characteristic have dimension
bounded by their dimensions over a field containing the integral Laurent coefficient ring.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti

variable {I : Type*} [DecidableEq I]

/-- At every nonzero field parameter the multidegree word span in the Cartan half has dimension
at most its dimension at the Laurent indeterminate in any field containing the Laurent ring. -/
theorem CartanDatum.finrank_half_wordSpan_le {X Y K L : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Field K] [Field L]
    [Algebra ℤ[T;T⁻¹] L] [FaithfulSMul ℤ[T;T⁻¹] L]
    (D : CartanDatum I X Y) (q : Kˣ) (ν : I →₀ ℕ) :
    Module.finrank K (GradedAlgebra.wordSpan K
      (halfGenerator (cartanBraiding D (q : K)) (cartanBraiding_symm D (q : K)))
      (fun i => Finsupp.single i 1) ν) ≤
    Module.finrank L (GradedAlgebra.wordSpan L
      (halfGenerator (cartanBraiding D (laurentParameter L))
        (cartanBraiding_symm D (laurentParameter L)))
      (fun i => Finsupp.single i 1) ν) := by
  let χ (i j : I) := (LaurentPolynomial.T ((D.symmetrizer i : ℤ) * D.cartan i j) : ℤ[T;T⁻¹])
  let f := (laurentEval (R := ℤ) q).toRingHom
  let g := algebraMap ℤ[T;T⁻¹] L
  have hf : (fun i j => f (χ i j)) = cartanBraiding D (q : K) := by
    funext i j
    simp [f, χ, laurentEval_T, Units.val_zpow_eq_zpow_val, ← zpow_natCast, zpow_mul]
  have hg : (fun i j => g (χ i j)) = cartanBraiding D (laurentParameter L) := by
    funext i j
    simp [g, χ, ← zpow_natCast, zpow_mul]
  have hχ : ∀ i j, χ i j = χ j i :=
    fun i j => congrArg LaurentPolynomial.T (D.symmetrizer_mul_cartan i j)
  have hker : RingHom.ker g = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot g).mp (FaithfulSMul.algebraMap_injective _ _)
  -- The symmetry proofs depend on the braidings being rewritten.
  rw! [← hf, ← hg]
  exact finrank_half_wordSpan_le_of_specialization χ hχ f g (hker.le.trans bot_le) ν

end TauCeti
