/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Generation
import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Separation
import TauCeti.FieldTheory.FunctionField.Differential.VectorField
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.RingTheory.Derivation.HomogeneousRelations

/-!
# First-order deformations of a complete linear system

Let `F / k` be a function field of genus `g` over an algebraically closed field and let `D` be a
divisor of degree at least `2g + 1`. The elements of `L(D)` are the homogeneous coordinates of an
embedding of the regular projective model of `F` in projective space. An endomorphism `χ` of `L(D)`
is an infinitesimal projective transformation. It is tangent to the embedded curve if every
homogeneous relation between the elements `f` of `L(D)` also holds between the elements `f + ε χ(f)`
of the dual numbers `F[ε]`.

If `g ≥ 2`, then `χ` is a scalar. The deformation that `f + ε χ(f)` induces on the quotients of the
homogeneous coordinates comes from a derivation of `F`. This derivation is regular at every place,
because a quotient of two elements of `L(D)` is a uniformizer there, and hence it is zero. So `χ` is
multiplication by a function, and this function is a constant because `χ` has an eigenvector.

## Main results

* `TauCeti.Divisor.exists_eq_smul_one_of_forall_isHomogeneous`: **over an algebraically closed field
  and in genus `g ≥ 2`, the only first-order deformations of a complete linear system of degree at
  least `2g + 1` that preserve its homogeneous relations are the scalar ones.**

## References

* The Stacks Project Authors, *The Stacks Project*, Lemma 53.26.3 (tag 0E69; a stable curve has no
  nonzero vector fields).
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ.
  Math. IHÉS 36 (1969), 75–109, §1 (a stable curve has no nonzero vector fields).
-/

public section

open TrivSqZeroExt MvPolynomial

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **In genus at least two, the only first-order deformations of a complete linear system of large
degree that preserve its homogeneous relations are the scalar ones.** Let `F / k` be a function
field of genus `g ≥ 2` over an algebraically closed field, `D` a divisor of degree at least
`2g + 1`, and `χ` a linear endomorphism of `L(D)`. If every homogeneous relation over `k` between
the elements `f` of `L(D)` also holds in `F[ε]` between the elements `f + ε χ(f)`, then `χ` is
multiplication by an element of `k`. -/
theorem Divisor.exists_eq_smul_one_of_forall_isHomogeneous [IsAlgClosed k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) + 1 ≤ degree D) (χ : Module.End k (riemannRochSpace D))
    (h : ∀ (n : ℕ) (p : MvPolynomial (riemannRochSpace D) k), p.IsHomogeneous n →
      aeval (fun f : riemannRochSpace D ↦ (f : F)) p = 0 →
        aeval (fun f : riemannRochSpace D ↦ (inl (f : F) + inr (χ f : F) : DualNumber F)) p = 0) :
    ∃ c : k, χ = c • 1 := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hP (P : Place k F) := exists_mem_ord_eq_and_ord_div_eq_one hF hex P (D := D) (by
    rwa [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one])
  obtain ⟨P₀⟩ := Place.nonempty hF
  obtain ⟨-, -, s₀, hs₀, -, hs₀0, -, -⟩ := hP P₀
  obtain ⟨d, hd⟩ := exists_derivation_apply_div_mul_eq_of_forall_isHomogeneous
    (a := fun f : riemannRochSpace D ↦ (f : F)) (i₀ := ⟨s₀, hs₀⟩) (by
      have htop := adjoin_div_riemannRochSpace_eq_top hF hex hD hs₀0
      rwa [Set.image_eq_range] at htop) h
  -- the derivation is regular at every place, hence zero
  have hd0 : d = 0 := derivation_eq_zero_of_two_le_genus hF hex hg fun P z hz ↦ by
    obtain ⟨f, hf, s, hs, -, hs0, hsP, hfs⟩ := hP P
    have hint (u : riemannRochSpace D) : (u : F) / s ∈ P.integers := by
      rw [← P.mul_mem_filtration_ord_iff hs0, mul_div_cancel₀ _ hs0, hsP, P.mem_filtration_iff,
        neg_neg]
      exact mem_riemannRochSpace_iff.mp u.property P
    obtain ⟨-, _⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF hfs
    have := P.isSeparable_residueField_of_perfectField hF
    refine P.derivation_mem_integers hfs ?_ hz
    have hdfs : d (f / s) = χ ⟨f, hf⟩ / s - f / s * (χ ⟨s, hs⟩ / s) := by
      rw [← mul_div_assoc, ← sub_div, eq_div_iff hs0]
      exact hd ⟨f, hf⟩ ⟨s, hs⟩ hs0
    rw [hdfs]
    exact P.integers.sub_mem (hint _) (P.integers.mul_mem _ _ (hint ⟨f, hf⟩) (hint _))
  -- so `χ` is multiplication by a function, which is constant because `χ` has an eigenvector
  have := finiteDimensional_riemannRochSpace hF D
  have : Nontrivial (riemannRochSpace D) :=
    ⟨⟨s₀, hs₀⟩, 0, fun h0 ↦ hs₀0 (congrArg Subtype.val h0)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue χ
  obtain ⟨s, hs⟩ := hc.exists_hasEigenvector
  have hs0 : (s : F) ≠ 0 := fun h0 ↦ hs.2 (Subtype.ext h0)
  refine ⟨c, LinearMap.ext fun f ↦ Subtype.ext ?_⟩
  have hfs : (χ f : F) = c • (f : F) := by
    simpa only [hd0, zero_apply, zero_mul, hs.apply_eq_smul, Submodule.coe_smul, mul_smul_comm,
      div_mul_cancel₀ _ hs0, sub_eq_zero] using (hd f s hs0).symm
  rw [LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul, hfs]

end TauCeti
