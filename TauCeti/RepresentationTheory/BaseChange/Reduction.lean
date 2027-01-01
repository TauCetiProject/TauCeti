/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.AsModule
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RingTheory.Flat.ResidueBasis
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.Quotient

/-!
# Flatness and freeness of reduced representations

The comparison `Representation.baseChangeReduceModIdealEquiv` identifies the action on
`V / IV` with scalar extension to `R / I`. By `Representation.flat_asModule_baseChange`,
flatness over the monoid algebra of a commutative monoid passes to the quotient over
`(R / I)[G]` even when the coefficient map is not flat.

For a finite abelian `p`-group over a local ring of residue characteristic `p`, reducing
a flat group-ring module modulo any power of the maximal ideal gives a free module of
possibly infinite rank over the reduced group ring.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {R G V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section

variable [CommMonoid G] (ρ : Representation R G V) [Module.Flat R[G] ρ.asModule]

/-- If `V` is flat over `R[G]`, then `V / IV` is flat over `(R / I)[G]`. -/
theorem flat_asModule_reduceModIdeal (I : Ideal R) :
    Module.Flat (MonoidAlgebra (R ⧸ I) G) (ρ.reduceModIdeal I).asModule :=
  (Module.Flat.equiv_iff (TauCeti.Representation.asModuleLinearEquivOfEquiv
    (ρ.baseChangeReduceModIdealEquiv I))).mp (ρ.flat_asModule_baseChange _)

end

open IsLocalRing

/-- Over a local ring of residue characteristic `p`, a flat representation of a finite
abelian `p`-group becomes free over the group ring modulo any power of the maximal ideal. -/
theorem free_asModule_reduceModIdeal_pow_of_isPGroup [CommGroup G] [Finite G]
    (ρ : Representation R G V) [Module.Flat R[G] ρ.asModule]
    [IsLocalRing R] {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    (hG : IsPGroup p G) (n : ℕ) :
    Module.Free (MonoidAlgebra (R ⧸ maximalIdeal R ^ n) G)
      (ρ.reduceModIdeal (maximalIdeal R ^ n)).asModule := by
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.Free.of_subsingleton' _ _
  | succ n =>
    let I := maximalIdeal R ^ (n + 1)
    have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
    have hp : ¬IsUnit (p : R ⧸ I) := by
      rw [← map_natCast (Ideal.Quotient.mk I), isUnit_map_iff]
      exact (mem_maximalIdeal _).mp ((charP_residueField_iff Fact.out).mp inferInstance)
    have := ρ.flat_asModule_reduceModIdeal I
    have := TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup hp hG
    obtain ⟨k, -, hk⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map
      (R := R ⧸ I) (S := MonoidAlgebra (R ⧸ I) G)
    refine Module.free_of_flat_of_isNilpotent_maximalIdeal ⟨k * (n + 1), ?_⟩
    rw [pow_mul]
    refine eq_bot_iff.mpr ((Ideal.pow_right_mono hk (n + 1)).trans ?_)
    rw [← Ideal.map_pow, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.map_bot]

end Representation
