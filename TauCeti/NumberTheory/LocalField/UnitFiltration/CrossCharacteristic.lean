/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Homomorphism

/-!
# Local characters in different residue characteristics

A continuous homomorphism between the multiplicative groups of two nonarchimedean local fields
with different residue characteristics has open kernel. Its restriction to the unit group
`unitFiltration K 0` (the image of `𝒪[K]ˣ`) of the source has finite image.

The principal units in the source and target are pro-`p` and pro-`q` groups for the
distinct residue characteristics `p` and `q`.
Continuity and the coprime pro-p kernel theorem therefore supply an open subgroup of the
principal units in the kernel.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Every continuous homomorphism between the multiplicative groups of local fields of
different residue characteristics has open kernel. -/
theorem isOpen_ker_of_ne_residueChar (hne : ringChar 𝓀[K] ≠ ringChar 𝓀[L])
    (χ : Kˣ →ₜ* Lˣ) : IsOpen (χ.ker : Set Kˣ) := by
  let U := unitFiltration K 1
  let ψ : U →ₜ* Lˣ :=
    ⟨χ.toMonoidHom.comp U.subtype, χ.continuous.comp continuous_subtypeVal⟩
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] (ringChar 𝓀[K])
  have hq : (ringChar 𝓀[L]).Prime := CharP.char_is_prime 𝓀[L] (ringChar 𝓀[L])
  have hU : IsProP (ringChar 𝓀[K]) U := unitFiltration_one_isProP _ rfl
  have hV : IsProP (ringChar 𝓀[L]) (unitFiltration L 1) := unitFiltration_one_isProP _ rfl
  have hker : IsOpen (ψ.ker : Set U) := hU.isOpen_ker_of_coprime hV
    (isOpen_unitFiltration (K := L) 1) ((Nat.coprime_primes hp hq).mpr hne) ψ
  have hmap : IsOpen ((ψ.ker.map U.subtype : Subgroup Kˣ) : Set Kˣ) :=
    Subgroup.isOpen_map_subtype (isOpen_unitFiltration (K := K) 1) hker
  have hle : ψ.ker.map U.subtype ≤ χ.ker := by
    -- The bundled restriction was constructed from this composite homomorphism.
    have hψ : ψ.toMonoidHom = χ.toMonoidHom.comp U.subtype := rfl
    rw [hψ, ← MonoidHom.comap_ker]
    exact Subgroup.map_comap_le U.subtype χ.ker
  exact Subgroup.isOpen_mono hle hmap

/-- A continuous homomorphism between multiplicative groups of local fields of different
residue characteristics has finite image on the unit group `unitFiltration K 0`
(the image of `𝒪[K]ˣ`) of the source. -/
theorem finite_image_unitFiltration_zero_of_ne_residueChar
    (hne : ringChar 𝓀[K] ≠ ringChar 𝓀[L]) (χ : Kˣ →ₜ* Lˣ) :
    (χ '' (unitFiltration K 0 : Set Kˣ)).Finite := by
  let f := χ.toMonoidHom.comp (unitFiltration K 0).subtype
  have hker : IsOpen (f.ker : Set (unitFiltration K 0)) :=
    (isOpen_ker_of_ne_residueChar hne χ).preimage continuous_subtypeVal
  refine (f.finite_range_of_isOpen_ker hker).subset ?_
  rintro y ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

end TauCeti
