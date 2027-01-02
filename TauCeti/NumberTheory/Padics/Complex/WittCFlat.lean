/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Perfect
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.PreTilt.PadicInt
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action

/-!
# Frobenius and Galois actions on `W(C♭)`

Let `C♭` be the fraction field of the tilt of `𝓞_ℂ_[p]`. The ring `W(C♭)` is an algebra over
`ℤ_[p]` and over `A_inf = W(𝓞_ℂ_[p]♭)`. This file provides these structures and shows that the
Frobenius `φ` of `W(C♭)` and the action on it of `σ ∈ Gal(PadicAlgCl p / ℚ_p)`, or of any group
acting on `𝓞_ℂ_[p]`, are semilinear over `A_inf`.

Both are also `ℤ_[p]`-linear automorphisms of `W(C♭)`, by results valid for Witt vectors of general
rings of characteristic `p`: `φ` is `TauCeti.WittVector.frobeniusLinearEquiv p (CFlat p)`, and the
action of `σ` is Mathlib's `DistribMulAction.toLinearEquiv ℤ_[p] (WittVector p (CFlat p)) σ`, by the
instance `WittVector.smulCommClass_padicInt`. They commute, by `WittVector.frobenius_smul`.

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
* `TauCeti.PadicComplexInt.wittCFlatAlgebraPadicInt`,
  `TauCeti.PadicComplexInt.wittCFlatAlgebraAinf`: `W(C♭)` as an algebra over `ℤ_[p]` and over
  `A_inf`.

## Main statements

* `TauCeti.PadicComplexInt.frobeniusEquiv_ainf_smul`: `φ (r x) = φ(r) φ(x)` for `r ∈ A_inf` and
  `x ∈ W(C♭)`.
* `TauCeti.PadicComplexInt.wittCFlatSMulDistribClass`: `σ (r x) = σ(r) σ(x)` for `r ∈ A_inf` and
  `x ∈ W(C♭)`.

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

/-- The Frobenius of `W(C♭)` is semilinear over the Frobenius of `A_inf`. -/
theorem frobeniusEquiv_ainf_smul (r : WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (x : WittVector p (CFlat p)) :
    WittVector.frobeniusEquiv p (CFlat p) (r • x) =
      WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) r •
        WittVector.frobeniusEquiv p (CFlat p) x := by
  simp only [Algebra.smul_def, map_mul, algebraMap_ainf_wittCFlat_apply,
    WittVector.map_frobeniusEquiv]

/-- The action of a group on `W(C♭)` through its action on `𝓞_ℂ_[p]` is semilinear over its action
on `A_inf`. -/
scoped instance wittCFlatSMulDistribClass {G : Type*} [Group G] [MulSemiringAction G 𝓞_ℂ_[p]] :
    SMulDistribClass G (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (WittVector p (CFlat p)) :=
  ⟨fun g r x ↦ by simp only [Algebra.smul_def, smul_mul', algebraMap_ainf_wittCFlat_apply,
    WittVector.map_algebraMap_fractionRing_smul]⟩

end TauCeti.PadicComplexInt
