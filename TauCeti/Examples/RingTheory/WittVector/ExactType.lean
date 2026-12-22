/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.ExactType
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Checks for Witt modules of constant type

Over every perfect ring `R` of characteristic `p`, the split module `∏ j, W(R) ⧸ p ^ μ j` has type
`μ` at the perfect closure of each residue field of `R`. So the family of points in the criterion
for constant type exists, and the `p`-adic filtration of this module is a Demazure filtration of
type `μ`. For `μ = (2, 1, 0)` its graded pieces are finite projective over `R` of ranks two, one
and zero.
-/

public section

open IsLocalRing Module TensorProduct WittVector

namespace TauCeti.Examples

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
  {ι : Type*} [Fintype ι] (μ : ι → ℕ)

/-- The `p`-adic filtration of the split module `∏ j, W(R) ⧸ p ^ μ j` is a Demazure filtration of
type `μ`. -/
theorem exists_demazureFiltration_pi_quotient_span_p_pow :
    ∃ F : (Ideal.span {(p : WittVector p R)}).DemazureFiltration μ
        (∀ j, WittVector p R ⧸ Ideal.span {(p : WittVector p R)} ^ μ j),
      ∀ i, F.N i = Ideal.span {(p : WittVector p R)} ^ i • ⊤ := by
  classical
  have (q : PrimeSpectrum R) : CharP q.asIdeal.ResidueField p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
      rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
  -- The points are the perfect closures of the residue fields.
  let φ (q : PrimeSpectrum R) : R →+* PerfectClosure q.asIdeal.ResidueField p :=
    (PerfectClosure.of _ p).comp (algebraMap R _)
  let (q : PrimeSpectrum R) :
      Algebra (WittVector p R) (WittVector p (PerfectClosure q.asIdeal.ResidueField p)) :=
    (WittVector.map (φ q)).toAlgebra
  refine (exists_demazureFiltration_N_eq_iff_forall_nonempty_linearEquiv φ (fun _ ↦ rfl)
    fun q ↦ ⟨q, ?_⟩).2 fun q ↦ ⟨?_⟩
  · rw [RingHom.ker_comp_of_injective _ (RingHom.injective _),
      Ideal.ker_algebraMap_residueField]
  · refine TensorProduct.piRight _ _ _ _ ≪≫ₗ LinearEquiv.piCongrRight fun j ↦
      (Ideal.quotMapEquivTensorQuot _).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ ?_
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p)]

-- For `μ = (2, 1, 0)` the graded pieces `p ^ i Q ⧸ p ^ (i + 1) Q` have ranks `2`, `1`, `0`.
example [Algebra (WittVector p R) R] (hR : algebraMap (WittVector p R) R = constantCoeff) :
    ∃ F : (Ideal.span {(p : WittVector p R)}).DemazureFiltration ![2, 1, 0]
        (∀ j, WittVector p R ⧸ Ideal.span {(p : WittVector p R)} ^ ![2, 1, 0] j),
      (∀ i, F.N i = Ideal.span {(p : WittVector p R)} ^ i • ⊤) ∧ ∀ q : PrimeSpectrum R,
        rankAtStalk (R := R) (R ⊗[WittVector p R] F.GradedPiece 0) q = 2 ∧
        rankAtStalk (R := R) (R ⊗[WittVector p R] F.GradedPiece 1) q = 1 ∧
        rankAtStalk (R := R) (R ⊗[WittVector p R] F.GradedPiece 2) q = 0 := by
  obtain ⟨F, hF⟩ := exists_demazureFiltration_pi_quotient_span_p_pow (p := p) (R := R) ![2, 1, 0]
  refine ⟨F, hF, fun q ↦ ⟨?_, ?_, ?_⟩⟩ <;>
  · rw [(F.finite_projective_rankAtStalk_gradedPiece hR _).2.2 q]
    decide

end TauCeti.Examples
