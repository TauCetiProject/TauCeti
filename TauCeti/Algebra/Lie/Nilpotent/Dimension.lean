/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Rank
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertIdeal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LieAutomorphism
import TauCeti.AlgebraicGeometry.Nilpotent.Dimension
import TauCeti.LinearAlgebra.SymmetricAlgebra.KrullDimension
import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.HilbertIdeal
import TauCeti.RingTheory.Ideal.Height

/-!
# Dimension of the nilpotent cone of a Killing Lie algebra

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically
closed field `K` of characteristic zero. By Chevalley's theorem
(`TauCeti.exists_bijective_aeval_lieInvariants_dual`), the invariant polynomial functions
`S(L*)^L` form a polynomial algebra on `rank L` homogeneous generators of positive degree. By
`Subalgebra.symmetricAlgebraHilbertIdeal_eq_span_of_surjective`, any generating family of `S(L*)^L`
vanishing at the origin spans the Hilbert ideal `(S(L*)^L)₊ · S(L*)`
(`TauCeti.exists_symmetricAlgebraHilbertIdeal_lieInvariants_eq_span`), whose zero locus is the
nilpotent cone `𝒩` of `L`.

Realizing `L` as the tangent Lie algebra of the connected algebraic group `Aut(L)°` whose
coordinate Hopf algebra is `TauCeti.GeneralLinear.lieAutomorphismIdentityComponent`, and using the
identification of group and Lie invariants (`TauCeti.adjointInvariantPolynomials_eq_lieInvariants`),
transports the geometric theorems for the nilpotent cone of a connected Killing group
(`TauCeti.AlgebraicGeometry.Nilpotent.Dimension`) to `L`:

* `TauCeti.isPrime_radical_symmetricAlgebraHilbertIdeal_lieInvariants`: the radical of
  `(S(L*)^L)₊ · S(L*)` is prime (irreducibility of the nilpotent cone).
* `TauCeti.ringKrullDim_quotient_symmetricAlgebraHilbertIdeal_lieInvariants` and
  `TauCeti.topologicalKrullDim_zeroLocus_symmetricAlgebraHilbertIdeal_lieInvariants`: the coordinate
  ring `S(L*) ⧸ (S(L*)^L)₊ · S(L*)` and the zero locus `V((S(L*)^L)₊ · S(L*))` have Krull
  dimension `dim L - rank L`.
* `TauCeti.height_symmetricAlgebraHilbertIdeal_lieInvariants` and
  `TauCeti.height_radical_symmetricAlgebraHilbertIdeal_lieInvariants`: the Hilbert ideal and its
  radical have height `rank L`.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963),
  327–404, Theorem 0.1 and §3.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §4.1.
* J. E. Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, §6.2.
-/

public section

open Module

namespace TauCeti

universe u v

section NilpotentConeDimension

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
  (L : Type v) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- Identifying the nilpotent cone ideal of `Aut(L)°` with the Lie-invariant Hilbert ideal of `L`
under the cotangent-dual Lie equivalence. -/
private theorem map_nilpotentConeIdeal_lieAutomorphismIdentityComponent :
    (nilpotentConeIdeal K (GeneralLinear.lieAutomorphismIdentityComponent K L)).map
        (SymmetricAlgebra.dualSymmetricEquivOfLieEquiv
          (GeneralLinear.lieAutomorphismIdentityComponentCotangentDualLieEquiv K L)).toRingHom =
      (SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal := by
  let _ := FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent
    (GeneralLinear.lieAutomorphismGroup K L)
  rw [nilpotentConeIdeal_eq_hilbertIdeal_lieInvariants]
  exact SymmetricAlgebra.map_symmetricAlgebraHilbertIdeal_of_lieEquiv
    (GeneralLinear.lieAutomorphismIdentityComponentCotangentDualLieEquiv K L)

/-- **Primality of the radical of the Lie-invariant Hilbert ideal.** For a finite-dimensional Lie
algebra `L` with nondegenerate Killing form over an algebraically closed field of characteristic
zero, the radical of `(S(L*)^L)₊ · S(L*)` is prime. -/
theorem isPrime_radical_symmetricAlgebraHilbertIdeal_lieInvariants :
    ((SymmetricAlgebra.lieInvariants K L
      (Dual K L)).symmetricAlgebraHilbertIdeal).radical.IsPrime := by
  let H := GeneralLinear.lieAutomorphismIdentityComponent K L
  let _ : ConnectedSpace (PrimeSpectrum H) :=
    FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent
      (GeneralLinear.lieAutomorphismGroup K L)
  let Φ := SymmetricAlgebra.dualSymmetricEquivOfLieEquiv
    (GeneralLinear.lieAutomorphismIdentityComponentCotangentDualLieEquiv K L)
  have hp : (nilpotentConeIdeal K H).radical.IsPrime :=
    isPrime_radical_nilpotentConeIdeal (k := K) (H := H)
  have hker : RingHom.ker Φ.toRingHom ≤ nilpotentConeIdeal K H := by
    rw [(RingHom.injective_iff_ker_eq_bot Φ.toRingHom).mp Φ.injective]
    exact bot_le
  rw [← map_nilpotentConeIdeal_lieAutomorphismIdentityComponent K L,
    ← Ideal.map_radical_of_surjective Φ.surjective hker]
  exact Ideal.map_isPrime_of_equiv Φ.toRingEquiv

/-- **Dimension of the nilpotent cone of a Killing Lie algebra (coordinate ring).** For a
finite-dimensional Lie algebra `L` with nondegenerate Killing form over an algebraically closed
field of characteristic zero, `S(L*) ⧸ (S(L*)^L)₊ · S(L*)` has Krull dimension `dim L - rank L`. -/
theorem ringKrullDim_quotient_symmetricAlgebraHilbertIdeal_lieInvariants :
    ringKrullDim (_root_.SymmetricAlgebra K (Dual K L) ⧸
        (SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal) =
      ((Module.finrank K L - LieAlgebra.rank K L : ℕ) : WithBot ℕ∞) := by
  let H := GeneralLinear.lieAutomorphismIdentityComponent K L
  let _ : ConnectedSpace (PrimeSpectrum H) :=
    FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent
      (GeneralLinear.lieAutomorphismGroup K L)
  let e : Dual K (Bialgebra.CotangentSpace K H) ≃ₗ⁅K⁆ L :=
    GeneralLinear.lieAutomorphismIdentityComponentCotangentDualLieEquiv K L
  let Φ := SymmetricAlgebra.dualSymmetricEquivOfLieEquiv e
  let qEquiv := Ideal.quotientEquiv (nilpotentConeIdeal K H)
    (SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal Φ.toRingEquiv
    (map_nilpotentConeIdeal_lieAutomorphismIdentityComponent K L).symm
  rw [← ringKrullDim_eq_of_ringEquiv qEquiv,
    ringKrullDim_quotient_nilpotentConeIdeal (k := K) (H := H),
    e.toLinearEquiv.finrank_eq, e.rank_eq]

/-- **Dimension of the nilpotent cone of a Killing Lie algebra (zero locus).** For a
finite-dimensional Lie algebra `L` with nondegenerate Killing form over an algebraically closed
field of characteristic zero, `V((S(L*)^L)₊ · S(L*)) ⊆ Spec S(L*)` has Krull dimension
`dim L - rank L`. -/
theorem topologicalKrullDim_zeroLocus_symmetricAlgebraHilbertIdeal_lieInvariants :
    topologicalKrullDim (PrimeSpectrum.zeroLocus
        ((SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal :
          Set (_root_.SymmetricAlgebra K (Dual K L)))) =
      ((Module.finrank K L - LieAlgebra.rank K L : ℕ) : WithBot ℕ∞) := by
  rw [Ideal.topologicalKrullDim_zeroLocus,
    ringKrullDim_quotient_symmetricAlgebraHilbertIdeal_lieInvariants]

/-- **Height of the Lie-invariant Hilbert ideal.** For a finite-dimensional Lie algebra `L` with
nondegenerate Killing form over an algebraically closed field of characteristic zero, the ideal
`(S(L*)^L)₊ · S(L*)` has height `rank L`. -/
theorem height_symmetricAlgebraHilbertIdeal_lieInvariants :
    ((SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal).height =
      LieAlgebra.rank K L := by
  let P := _root_.SymmetricAlgebra K (Dual K L)
  let I := (SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal
  have : IsDomain P := NoZeroDivisors.to_isDomain _
  have : I.radical.IsPrime := isPrime_radical_symmetricAlgebraHilbertIdeal_lieInvariants K L
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K I.radical
  have hrad_dim : ringKrullDim (P ⧸ I.radical) = ringKrullDim (P ⧸ I) := by
    rw [← Ideal.topologicalKrullDim_zeroLocus, PrimeSpectrum.zeroLocus_radical,
      Ideal.topologicalKrullDim_zeroLocus]
  have hP_dim : ringKrullDim P = Module.finrank K L := by
    rw [SymmetricAlgebra.ringKrullDim_eq_finrank K (Dual K L), Subspace.dual_finrank_eq]
  rw [hrad_dim, ringKrullDim_quotient_symmetricAlgebraHilbertIdeal_lieInvariants, hP_dim] at hsum
  have hrk : LieAlgebra.rank K L ≤ Module.finrank K L := LieAlgebra.rank_le_finrank K L
  set ht : ℕ∞ := I.radical.height
  have hsum' : (ht : WithBot ℕ∞) +
      (((Module.finrank K L - LieAlgebra.rank K L : ℕ) : ℕ∞) : WithBot ℕ∞) =
        (((Module.finrank K L : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    simpa only [WithBot.coe_natCast] using hsum
  rw [← WithBot.coe_add] at hsum'
  have hnat : ht + (Module.finrank K L - LieAlgebra.rank K L : ℕ∞) =
      (Module.finrank K L : ℕ∞) := WithBot.coe_injective hsum'
  have hne : ht ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hnat
    exact ENat.natCast_ne_top _ hnat.symm
  lift ht to ℕ using hne with n hn
  norm_cast at hnat
  have : n = LieAlgebra.rank K L := by omega
  rw [← Ideal.height_radical]
  change ht = _
  rw [← hn, this]

/-- **Height of the radical of the Lie-invariant Hilbert ideal.** For a finite-dimensional Lie
algebra `L` with nondegenerate Killing form over an algebraically closed field of characteristic
zero, the prime ideal `√((S(L*)^L)₊ · S(L*))` has height `rank L`. -/
theorem height_radical_symmetricAlgebraHilbertIdeal_lieInvariants :
    ((SymmetricAlgebra.lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal).radical.height =
      LieAlgebra.rank K L := by
  simp [height_symmetricAlgebraHilbertIdeal_lieInvariants]

end NilpotentConeDimension

end TauCeti
