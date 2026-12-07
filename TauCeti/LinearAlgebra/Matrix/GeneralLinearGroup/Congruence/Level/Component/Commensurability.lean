/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine
import TauCeti.Algebra.Module.Lattice.Stabilizer
import TauCeti.RingTheory.FractionalIdeal.Lattice

/-!
# Commensurability and finite cusp sets of component groups

Over a Dedekind domain with finite quotients, any two nonzero-level component groups are
commensurable. Each is the stabilizer of a pair of full lattices. In particular, when the class
group is finite, the component group's orbits on the projective line over the fraction field form
a finite cusp set. This applies to every ideal-class component of a Bianchi congruence group.
-/

public section

open Matrix FractionalIdeal MulAction
open scoped nonZeroDivisors LinearAlgebra.Projectivization Pointwise

namespace TauCeti.Gamma0Component

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

variable [IsNoetherianRing A] in
/-- The column submodule associated with a nonzero fractional ideal is a full lattice. -/
theorem isFullLattice_lattice (𝔞 : FractionalIdeal A⁰ K) (h𝔞 : 𝔞 ≠ 0) :
    (lattice 𝔞).IsFullLattice K := by
  have := IsDomain.of_faithfulSMul A K
  have h (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) : (I : Submodule A K).IsFullLattice K :=
    I.isFullLattice hI (I.fg_of_isNoetherianRing le_rfl)
  let S : Fin 2 → Submodule A K :=
    ![((1 : FractionalIdeal A⁰ K) : Submodule A K), (𝔞 : Submodule A K)]
  have (i : Fin 2) : (S i).IsFullLattice K := by
    fin_cases i
    · exact h 1 one_ne_zero
    · exact h 𝔞 h𝔞
  have hS : Submodule.pi Set.univ S = lattice 𝔞 := by
    ext v
    simp [S, Submodule.mem_pi, Fin.forall_fin_two]
  exact hS ▸ Submodule.IsFullLattice.pi (A := K) S

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

/-- Component groups at nonzero levels and with nonzero fractional ideals are commensurable,
even when the fractional ideals represent different ideal classes. -/
theorem commensurable {I J : Ideal A} {𝔞 𝔟 : FractionalIdeal A⁰ K}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) :
    (Gamma0Component I 𝔞).Commensurable (Gamma0Component J 𝔟) := by
  have := isFullLattice_lattice 𝔞 h𝔞
  have := isFullLattice_lattice 𝔟 h𝔟
  have := isFullLattice_lattice (𝔞 * I : FractionalIdeal A⁰ K)
    (mul_ne_zero h𝔞 (coeIdeal_ne_zero' le_rfl |>.mpr hI))
  have := isFullLattice_lattice (𝔟 * J : FractionalIdeal A⁰ K)
    (mul_ne_zero h𝔟 (coeIdeal_ne_zero' le_rfl |>.mpr hJ))
  rw [← stabilizer_lattice_inf_stabilizer_lattice I (isUnit_iff_ne_zero.mpr h𝔞),
    ← stabilizer_lattice_inf_stabilizer_lattice J (isUnit_iff_ne_zero.mpr h𝔟)]
  have hc (L M : Submodule A (Fin 2 → K)) [L.IsFullLattice K] [M.IsFullLattice K] :
      (stabilizer (GL (Fin 2) K) L).Commensurable (stabilizer (GL (Fin 2) K) M) :=
    Submodule.IsFullLattice.commensurable_stabilizer (K := K) L M
  exact (hc (lattice 𝔞) (lattice 𝔟)).inf_left (hc (lattice (𝔞 * I)) (lattice 𝔟))
    |>.inf_right ((hc (lattice 𝔞) (lattice (𝔟 * J))).inf_left
      (hc (lattice (𝔞 * I)) (lattice (𝔟 * J))))

/-- The cusps of each nonzero-level component group form a finite set when the class group is
finite. -/
theorem finite_orbitRel_quotient [Finite (ClassGroup A)] {I : Ideal A}
    {𝔞 : FractionalIdeal A⁰ K} (hI : I ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) :
    Finite (orbitRel.Quotient (Gamma0Component I 𝔞) (ℙ K (Fin 2 → K))) := by
  apply Projectivization.finite_orbitRel_quotient_of_relIndex_range_map_ne_zero (A := A)
  have h := (commensurable (J := ⊤) (𝔟 := 1) hI top_ne_bot h𝔞 one_ne_zero).1
  rwa [← map_GL2K0, GL2K0_top, ← MonoidHom.range_eq_map,
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at h

end TauCeti.Gamma0Component
