/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Dictionary
import TauCeti.RingTheory.Perfectoid.ACris.AwayPeriod.BDeRham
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

For a primitive root system, inverting the dictionary's `μ` gives the rational square: the composite
`A_inf[1/μ] → B_cris → B_dR` restricts on `A_inf` to the dictionary's arrow `A_inf → B_dR⁺`
followed by `B_dR⁺ → B_dR`. For `ε = 1` the localization `A_inf[1/μ] = A_inf[1/0]` is the zero
ring, which maps to no nonzero ring, such as a nonzero period ring.
-/

open Ideal TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued TauCeti.Perfectoid.ACris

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
    (SpecializationDictionary.standard 𝒪[C] p (ACris p (xi p ε)) (algebraMap _ _)
      (ACris.toBDeRhamPlus (PreTilt.fontaineTheta_xi_eq_zero ε hζ)
        (PreTilt.isRegular_natCast_xi ε hζ).toIsWeaklyRegular) ε).IsNormalized p :=
  SpecializationDictionary.standard_isNormalized (isRingOfIntegralElements_integer C)
    (ACris.toBDeRhamPlus_comp_algebraMap _ _) hε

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

-- The element inverted in `A_inf[1/μ] → B_cris` is the period `μ` of the standard dictionary.
example {Acrys : Type*} [CommRing Acrys] (toAcrys : WittVector p (PreTilt 𝒪[C] p) →+* Acrys)
    (acrysToBdRPlus : Acrys →+* BDeRhamPlus 𝒪[C] p) (ε : PreTilt 𝒪[C] p) :
    (SpecializationDictionary.standard 𝒪[C] p Acrys toAcrys acrysToBdRPlus ε).mu = mu p ε := by
  rw [SpecializationDictionary.standard_mu, TauCeti.WittVector.cyclotomicMu_def, mu_eq]

-- The rational square: for a primitive root system, `A_inf[1/μ] → B_cris → B_dR` restricts on
-- `A_inf` to the arrow `A_inf → B_dR⁺` of the standard dictionary followed by `B_dR⁺ → B_dR`.
example {ε : PreTilt 𝒪[C] p} (hε : ε.IsPrimitiveRootSystem) (a : WittVector p (PreTilt 𝒪[C] p)) :
    have hζ := hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    BCrisAwayPeriod.toBDeRham (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (PreTilt.ker_fontaineTheta_eq_span_xi ε hζ) maximalIdeal_bDeRhamPlus_integer
        (BCrisAwayPeriod.ofAwayMu p ε (algebraMap _ _ a)) =
      algebraMap (BDeRhamPlus 𝒪[C] p) (BDeRham 𝒪[C] p)
        ((SpecializationDictionary.standard 𝒪[C] p (ACris p (xi p ε)) (algebraMap _ _)
          (ACris.toBDeRhamPlus (PreTilt.fontaineTheta_xi_eq_zero ε hζ)
            (PreTilt.isRegular_natCast_xi ε hζ).toIsWeaklyRegular) ε).toBdRPlus a) := by
  intro hζ
  rw [SpecializationDictionary.standard_toBdRPlus]
  exact BCrisAwayPeriod.toBDeRham_ofAwayMu_algebraMap _ _ _ a

-- For `ε = 1`, `μ = 0`, so `A_inf[1/μ]` is the zero ring and maps to no nonzero ring.
example {T : Type*} [CommRing T] [Nontrivial T] :
    IsEmpty (Localization.Away (mu p (1 : PreTilt 𝒪[C] p)) →+* T) := by
  refine ⟨fun f ↦ ?_⟩
  have := f.domain_nontrivial
  have : Subsingleton (Localization.Away (mu p (1 : PreTilt 𝒪[C] p))) :=
    IsLocalization.subsingleton (M := Submonoid.powers (mu p (1 : PreTilt 𝒪[C] p))) (by
      rw [mu_one]
      exact Submonoid.mem_powers 0)
  exact not_subsingleton _ this

end TauCeti.Examples
