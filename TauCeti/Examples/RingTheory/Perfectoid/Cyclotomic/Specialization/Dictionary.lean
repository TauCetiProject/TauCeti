/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Dictionary
import TauCeti.RingTheory.Perfectoid.ACris.BDeRhamPlus
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Checks for the specialization dictionary of `A_inf`

Let `C` be a complete algebraically closed nonarchimedean field of characteristic zero which is
perfectoid at `p`, with valuation ring `O_C` and residue field `k`. Its tilt has a primitive root
system `ε`, and for every such `ε` the standard dictionary is normalized; putting `A_inf[1/p]` in
place of `A_cris`, with its canonical maps, gives a dictionary with no parameter left, and so
does the crystalline ring `A_cris` of `ξ` itself with the map `A_cris → B_dR⁺`. On the former,
Fontaine's map `θ` kills `ξ` while the Witt residue specialization sends `ξ` to `p ≠ 0` in
`W(k)`, so a dictionary that replaced `w` by `θ` would fail `w(ξ) = p`. On the other side, the
trivial system `ε = 1` gives `μ = 0` and is not primitive, and neither is the delayed system
`ε ^ p` of a primitive `ε`, although the untilt of its second root `ε ^ (1 / p)` is not `1`.
-/

open Ideal TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

namespace TauCeti.Examples

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [CharZero C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (span {(p : 𝒪[C])}) 𝒪[C]]

-- `O_C♭` contains a primitive root system.
example : ∃ ε : PreTilt 𝒪[C] p, ε.IsPrimitiveRootSystem :=
  have : IsAbsolutelyIntegrallyClosed 𝒪[C] :=
    IsAbsolutelyIntegrallyClosed.of_isIntegrallyClosed_of_isAlgClosed C
  PreTilt.exists_isPrimitiveRootSystem

-- With `A_inf[1/p]` in place of `A_cris`, the standard dictionary of a primitive root system is
-- normalized.
example {ε : PreTilt 𝒪[C] p} (hε : ε.IsPrimitiveRootSystem) :
    (SpecializationDictionary.standard 𝒪[C] p
      (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p))) (algebraMap _ _) (algebraMap _ _)
      ε).IsNormalized p :=
  SpecializationDictionary.standard_isNormalized (isRingOfIntegralElements_integer C)
    (RingHom.ext fun x ↦ (toBDeRhamPlus_apply 𝒪[C] p x).symm) hε

-- With the crystalline ring `A_cris` of `ξ` and the map `A_cris → B_dR⁺`, the standard dictionary
-- of a primitive root system is normalized.
example {ε : PreTilt 𝒪[C] p} (hε : ε.IsPrimitiveRootSystem) :
    have hζ := hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    (SpecializationDictionary.standard 𝒪[C] p (ACris.Principal p (xi p ε)) (algebraMap _ _)
      (ACris.Principal.toBDeRhamPlus (PreTilt.fontaineTheta_xi_eq_zero ε hζ)
        (PreTilt.isRegular_natCast_xi ε hζ).toIsWeaklyRegular) ε).IsNormalized p :=
  SpecializationDictionary.standard_isNormalized (isRingOfIntegralElements_integer C)
    (ACris.Principal.toBDeRhamPlus_comp_algebraMap _ _) hε

-- `θ(ξ) = 0` and `θ(μ) = 0`, but `w(ξ) = p ≠ 0` in `W(k)`: replacing `w` by `θ` breaks `w(ξ) = p`.
example {ε : PreTilt 𝒪[C] p} (hε : ε.IsPrimitiveRootSystem) :
    let d := SpecializationDictionary.standard 𝒪[C] p
      (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p))) (algebraMap _ _) (algebraMap _ _) ε
    d.theta d.xi = 0 ∧ d.theta d.mu = 0 ∧ d.witt d.xi = p ∧ d.witt d.xi ≠ 0 := by
  intro d
  have h : d.IsNormalized p :=
    SpecializationDictionary.standard_isNormalized (isRingOfIntegralElements_integer C)
    (RingHom.ext fun x ↦ (toBDeRhamPlus_apply 𝒪[C] p x).symm) hε
  have : CharP (IsLocalRing.ResidueField 𝒪[C]) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
      rw [← map_natCast (IsLocalRing.residue 𝒪[C]), IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact Fact.out
  refine ⟨h.theta_xi, h.theta_mu, h.witt_xi, ?_⟩
  rw [h.witt_xi]
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

-- The trivial system `ε = 1` gives `μ = 0` and is not primitive.
example {Acrys : Type*} [CommRing Acrys] (toAcrys : WittVector p (PreTilt 𝒪[C] p) →+* Acrys)
    (acrysToBdRPlus : Acrys →+* BDeRhamPlus 𝒪[C] p) :
    (SpecializationDictionary.standard 𝒪[C] p Acrys toAcrys acrysToBdRPlus 1).mu = 0 ∧
      ¬(1 : PreTilt 𝒪[C] p).IsPrimitiveRootSystem := by
  simp [TauCeti.WittVector.cyclotomicMu_one, PreTilt.not_isPrimitiveRootSystem_one]

-- The delayed system `ε ^ p` is not primitive, though the untilt of `(ε ^ p) ^ (1 / p ^ 2)` is
-- not `1`.
example {ε : PreTilt 𝒪[C] p} (hε : ε.IsPrimitiveRootSystem) :
    ¬(frobeniusEquiv (PreTilt 𝒪[C] p) p ε).IsPrimitiveRootSystem ∧
      ((frobeniusEquiv (PreTilt 𝒪[C] p) p).symm^[2]
        (frobeniusEquiv (PreTilt 𝒪[C] p) p ε)).untilt ≠ 1 := by
  refine ⟨hε.not_isPrimitiveRootSystem_frobeniusEquiv, ?_⟩
  rw [Function.iterate_succ_apply, RingEquiv.symm_apply_apply, Function.iterate_one]
  exact hε.untilt_frobeniusEquiv_symm_ne_one

end TauCeti.Examples
