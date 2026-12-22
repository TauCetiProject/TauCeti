/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Length indices under scalar extension

Over a flat local extension, the two relative quotients in a signed lattice index
extend separately. Each length is multiplied by the length of the base residue field
after tensoring with the target ring. Localizing at a prime over a base prime identifies this factor
with the ramification index. Thus the signed index, not just the two containments
of lattices, is compatible with extension of the field of definition.

The lattice-index application is as in Levent Alpöge's formalization of the Riemann hypothesis
for Dirichlet L-functions, `GlobalTheory.T.extendedData_nonzero_index_places_correspond_alt`
([source](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56ba)).
-/

public section

open IsLocalRing LinearMap Module TensorProduct

namespace Submodule

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

section Local

variable [Flat R S] [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

/-- Scalar extension multiplies a relative quotient length by the `S`-length of `S / 𝔪_R S`.
This includes infinite lengths. -/
theorem length_quotient_comap_subtype_baseChange (P Q : Submodule R M) :
    -- Fix the tensor product additive structure before synthesizing the nested quotient.
    letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
    length S (↥(P.baseChange S) ⧸ (Q.baseChange S).comap (P.baseChange S).subtype) =
      length R (P ⧸ Q.comap P.subtype) * length S (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  let : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
  let e := toBaseChange.toLinearEquiv S P
  have he : (P.baseChange S).subtype ∘ₗ e.toLinearMap = P.subtype.baseChange S := by
    -- The equivalence is the range restriction of the extended inclusion.
    ext x
    rfl
  let eQ := Quotient.equiv ((Q.comap P.subtype).baseChange S)
    ((Q.baseChange S).comap (P.baseChange S).subtype) e
    (by rw [baseChange_comap_of_flat, ← he, comap_comp, map_comap_eq_of_surjective e.surjective])
  let eT := AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S (Q.comap P.subtype)
  exact (eT.trans eQ).length_eq.symm.trans
    (IsLocalRing.length_baseChange R S (P ⧸ Q.comap P.subtype))

/-- The signed index scales by the `S`-length of `S / 𝔪_R S`. No containment between `P` and `Q`
is required. Infinite lengths use the same `toNat` convention as `lengthIndex`. -/
theorem lengthIndex_baseChange (P Q : Submodule R M) :
    (P.baseChange S).lengthIndex (Q.baseChange S) =
      (length S (S ⧸ (maximalIdeal R).map (algebraMap R S))).toNat * P.lengthIndex Q := by
  simp only [lengthIndex_def, length_quotient_comap_subtype_baseChange, ENat.toNat_mul,
    Nat.cast_mul]
  ring

end Local

/-- At a prime `q` over `p` in a flat extension `S/R`, the signed index of the scalar-extended
submodules is the signed index at `p` multiplied by the ramification index of `q` over `R`. -/
theorem lengthIndex_baseChange_atPrime [Flat R S] (P Q : Submodule R M)
    (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p] :
    ((P.baseChange S).baseChange (Localization.AtPrime q)).lengthIndex
        ((Q.baseChange S).baseChange (Localization.AtPrime q)) =
      (q.ramificationIdx R : ℤ) *
        (P.baseChange (Localization.AtPrime p)).lengthIndex
          (Q.baseChange (Localization.AtPrime p)) := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  let eS := AlgebraTensorModule.cancelBaseChange R S Sq Sq M
  let eP := AlgebraTensorModule.cancelBaseChange R Rp Sq Sq M
  have h (A B : Submodule R M) :
      ((A.baseChange S).baseChange Sq).lengthIndex ((B.baseChange S).baseChange Sq) =
        ((A.baseChange Rp).baseChange Sq).lengthIndex ((B.baseChange Rp).baseChange Sq) := by
    rw [← lengthIndex_map eS.injective, ← lengthIndex_map eP.injective]
    simp only [eS, eP, map_cancelBaseChange_baseChange_baseChange]
  rw [h P Q, lengthIndex_baseChange, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, ← Ideal.ramificationIdx_eq p q]

/-- In a flat integral extension with Noetherian target, the primes with nonzero signed index
upstairs are exactly the primes over the nonzero-index locus downstairs. The test is on the signed
index, so distinct localized submodules whose two relative lengths cancel are not counted. -/
theorem setOf_lengthIndex_baseChange_atPrime_ne_zero [Flat R S] [Algebra.IsIntegral R S]
    [IsNoetherianRing S] (P Q : Submodule R M) :
    {q : PrimeSpectrum S |
        ((P.baseChange S).baseChange (Localization.AtPrime q.asIdeal)).lengthIndex
          ((Q.baseChange S).baseChange (Localization.AtPrime q.asIdeal)) ≠ 0} =
      PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p : PrimeSpectrum R |
        (P.baseChange (Localization.AtPrime p.asIdeal)).lengthIndex
          (Q.baseChange (Localization.AtPrime p.asIdeal)) ≠ 0} := by
  ext q
  let p := PrimeSpectrum.comap (algebraMap R S) q
  have hq : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have he : (q.asIdeal.ramificationIdx R : ℤ) ≠ 0 := by
    exact_mod_cast (q.asIdeal.ramificationIdx_pos R).ne'
  simp only [Set.mem_ofPred_eq, Set.mem_preimage,
    lengthIndex_baseChange_atPrime P Q p.asIdeal q.asIdeal, mul_ne_zero_iff, and_iff_right he, p]

end Submodule
