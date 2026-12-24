/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Perfect
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action

/-!
# Frobenius and Galois actions on `W(C♭)`

Let `C♭` be the fraction field of the tilt of `𝓞_ℂ_[p]`. The ring `W(C♭)` is an algebra over
`ℤ_[p]` and over `A_inf = W(𝓞_ℂ_[p]♭)`. This file packages its Frobenius `φ` and the action of
`σ ∈ Gal(PadicAlgCl p / ℚ_p)` on it as `ℤ_[p]`-linear automorphisms, semilinear over `A_inf`.

The `ℤ_[p]`-linearity is what allows one to extend them to the module `W(C♭) ⊗_{ℤ_[p]} L` of a
`ℤ_[p]`-lattice `L` with an action `ρ` of a Galois group, as `φ ⊗ id` and `σ ⊗ ρ σ`. The
Breuil–Kisin modules of `L` are submodules of `W(C♭) ⊗_{ℤ_[p]} L`, cut out by `A_inf`-linear maps
from it to `B_dR`, whose `A_inf`-algebra structure is in
`TauCeti.RingTheory.Perfectoid.BDeRham.Ainf`.

The algebra structures over `ℤ_[p]` and `A_inf` are scoped instances in
`TauCeti.PadicComplexInt`, built on the `ℤ_[p]`-algebra structure of `A_inf`, which is scoped in
`TauCeti.Perfectoid.ACris`; files using them open both scopes. The Frobenius of `A_inf` is
`WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p)`.

## Main definitions

* `TauCeti.PadicComplexInt.CFlat`: the field `C♭`.
* `TauCeti.PadicComplexInt.frobWittCFlat`: the Frobenius of `W(C♭)`, a `ℤ_[p]`-linear
  automorphism.
* `TauCeti.PadicComplexInt.galWittCFlat`: the action of `σ` on `W(C♭)`, a `ℤ_[p]`-linear
  automorphism.

## Main statements

* `TauCeti.PadicComplexInt.frobWittCFlat_smul`, `TauCeti.PadicComplexInt.galWittCFlat_smul`: the
  two automorphisms are semilinear over the Frobenius of `A_inf` and the action of `σ` on `A_inf`.
* `TauCeti.PadicComplexInt.frobWittCFlat_galWittCFlat`: they commute.

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/Modules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

namespace TauCeti.PadicComplexInt

open scoped TauCeti.Perfectoid.ACris

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- `C♭`, the fraction field of the tilt of `𝓞_ℂ_[p]`. -/
abbrev CFlat : Type := FractionRing (PreTilt 𝓞_ℂ_[p] p)

instance : CharP (CFlat p) p := IsFractionRing.charP_of_isFractionRing (PreTilt 𝓞_ℂ_[p] p) p

instance : PerfectRing (CFlat p) p := IsFractionRing.perfectRing (PreTilt 𝓞_ℂ_[p] p) p

/-- `W(C♭)` is a `ℤ_[p]`-algebra. -/
scoped instance wittCFlatAlgebraPadicInt : Algebra ℤ_[p] (WittVector p (CFlat p)) :=
  (TauCeti.WittVector.padicIntHom p (CFlat p)).toAlgebra

/-- `W(C♭)` is an `A_inf`-algebra. -/
scoped instance wittCFlatAlgebraAinf :
    Algebra (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (WittVector p (CFlat p)) :=
  (WittVector.map (algebraMap (PreTilt 𝓞_ℂ_[p] p) (CFlat p))).toAlgebra

/-- The structure map `ℤ_[p] → W(C♭)` is `TauCeti.WittVector.padicIntHom`. -/
theorem algebraMap_padicInt_wittCFlat_apply (x : ℤ_[p]) :
    algebraMap ℤ_[p] (WittVector p (CFlat p)) x = TauCeti.WittVector.padicIntHom p (CFlat p) x := by
  rw [RingHom.algebraMap_toAlgebra]

/-- The structure map `A_inf → W(C♭)` is induced by the inclusion of the tilt in `C♭`. -/
theorem algebraMap_ainf_wittCFlat_apply (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (WittVector p (CFlat p)) r =
      WittVector.map (algebraMap (PreTilt 𝓞_ℂ_[p] p) (CFlat p)) r := by
  rw [RingHom.algebraMap_toAlgebra]

scoped instance : IsScalarTower ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (WittVector p (CFlat p)) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (TauCeti.WittVector.map_padicIntHom p (algebraMap _ (CFlat p)) x).symm

/-- The Frobenius of `W(C♭)`, a `ℤ_[p]`-linear automorphism. -/
def frobWittCFlat : WittVector p (CFlat p) ≃ₗ[ℤ_[p]] WittVector p (CFlat p) where
  __ := WittVector.frobeniusEquiv p (CFlat p)
  map_smul' c x := by
    simp [Algebra.smul_def, algebraMap_padicInt_wittCFlat_apply,
      TauCeti.WittVector.frobenius_padicIntHom]

/-- `frobWittCFlat` is the Witt-vector Frobenius. -/
@[simp]
theorem frobWittCFlat_apply (x : WittVector p (CFlat p)) :
    frobWittCFlat x = WittVector.frobeniusEquiv p (CFlat p) x :=
  (rfl)

/-- The Frobenius of `W(C♭)` is semilinear over the Frobenius of `A_inf`. -/
theorem frobWittCFlat_smul (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : WittVector p (CFlat p)) :
    frobWittCFlat (r • x) =
      WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) r • frobWittCFlat x := by
  simp only [frobWittCFlat_apply, Algebra.smul_def, map_mul, algebraMap_ainf_wittCFlat_apply,
    WittVector.map_frobeniusEquiv]

/-- The Frobenius of `W(C♭)` fixes `1`. -/
theorem frobWittCFlat_one : frobWittCFlat (1 : WittVector p (CFlat p)) = 1 := by
  rw [frobWittCFlat_apply, map_one]

/-- The action of `σ` on `W(C♭)`, a `ℤ_[p]`-linear automorphism. -/
def galWittCFlat (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    WittVector p (CFlat p) ≃ₗ[ℤ_[p]] WittVector p (CFlat p) where
  __ := MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (WittVector p (CFlat p)) σ
  map_smul' c x := by
    simp [Algebra.smul_def, algebraMap_padicInt_wittCFlat_apply, WittVector.smul_def,
      TauCeti.WittVector.map_padicIntHom]

/-- `galWittCFlat σ` is the action of `σ` on `W(C♭)`. -/
@[simp]
theorem galWittCFlat_apply (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : WittVector p (CFlat p)) : galWittCFlat σ x = σ • x :=
  (rfl)

/-- The action of `σ` on `W(C♭)` is semilinear over its action on `A_inf`. -/
theorem galWittCFlat_smul (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : WittVector p (CFlat p)) :
    galWittCFlat σ (r • x) = (σ • r) • galWittCFlat σ x := by
  simp only [galWittCFlat_apply, Algebra.smul_def, smul_mul', algebraMap_ainf_wittCFlat_apply,
    WittVector.map_algebraMap_fractionRing_smul]

/-- The Frobenius of `W(C♭)` commutes with the action of `σ`. -/
theorem frobWittCFlat_galWittCFlat (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : WittVector p (CFlat p)) :
    frobWittCFlat (galWittCFlat σ x) = galWittCFlat σ (frobWittCFlat x) := by
  simp only [frobWittCFlat_apply, galWittCFlat_apply, WittVector.frobeniusEquiv_apply,
    WittVector.frobenius_smul]

end TauCeti.PadicComplexInt
