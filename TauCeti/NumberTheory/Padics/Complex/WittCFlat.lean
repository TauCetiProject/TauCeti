/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration
public import TauCeti.RingTheory.Perfectoid.BDeRham.Action
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.Tilt
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.ACris.Basic

/-!
# Frobenius and Galois actions on `W(C♭)`

Let `C♭` be the fraction field of the tilt of `𝓞_ℂ_[p]`. The ring `W(C♭)` is an algebra over
`ℤ_[p]` and over `A_inf = W(𝓞_ℂ_[p]♭)`, and `B_dR` is an algebra over `A_inf` through
`A_inf → B_dR⁺ → B_dR`. This file packages the Frobenius of `W(C♭)` and the action of
`Gal(PadicAlgCl p / ℚ_p)` on it as `ℤ_[p]`-linear automorphisms, semilinear over `A_inf`, and
records how the Galois action on `B_dR` interacts with `A_inf` and with the maps `φ ^ {-a}`
followed by `A_inf → B_dR` (`TauCeti.shiftedToBDeRham`).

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

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/Modules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

@[expose] public section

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

scoped instance : IsScalarTower ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (WittVector p (CFlat p)) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (TauCeti.WittVector.map_padicIntHom p (algebraMap _ (CFlat p)) x).symm

scoped instance : SMulCommClass ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (WittVector p (CFlat p)) :=
  ⟨fun a r x ↦ by simp only [Algebra.smul_def]; ring⟩

/-- `B_dR` is an `A_inf`-algebra, through `A_inf → B_dR⁺ → B_dR`. -/
scoped instance bDeRhamAlgebraAinf :
    Algebra (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (BDeRham 𝓞_ℂ_[p] p) :=
  ((algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)).comp
    (TauCeti.toBDeRhamPlus 𝓞_ℂ_[p] p)).toAlgebra

/-- `B_dR` is a `ℤ_[p]`-algebra, through `A_inf`. -/
scoped instance bDeRhamAlgebraPadicInt : Algebra ℤ_[p] (BDeRham 𝓞_ℂ_[p] p) :=
  ((algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (BDeRham 𝓞_ℂ_[p] p)).comp
    (algebraMap ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p)))).toAlgebra

scoped instance : IsScalarTower ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (BDeRham 𝓞_ℂ_[p] p) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The Frobenius of `W(C♭)`, a `ℤ_[p]`-linear automorphism. -/
def frobWittCFlat : WittVector p (CFlat p) ≃ₗ[ℤ_[p]] WittVector p (CFlat p) where
  __ := WittVector.frobeniusEquiv p (CFlat p)
  map_smul' c x := by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      TauCeti.WittVector.frobenius_padicIntHom]

theorem frobWittCFlat_apply (x : WittVector p (CFlat p)) :
    frobWittCFlat x = WittVector.frobeniusEquiv p (CFlat p) x :=
  -- the linear equivalence is built on the ring equivalence
  rfl

/-- The Frobenius of `W(C♭)` is semilinear over the Frobenius of `A_inf`. -/
theorem frobWittCFlat_smul (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : WittVector p (CFlat p)) :
    frobWittCFlat (r • x) =
      WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) r • frobWittCFlat x := by
  simp only [frobWittCFlat_apply, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra,
    WittVector.map_frobeniusEquiv]

theorem frobWittCFlat_one : frobWittCFlat (1 : WittVector p (CFlat p)) = 1 := by
  simp [frobWittCFlat_apply]

/-- The action of `σ` on `W(C♭)`, a `ℤ_[p]`-linear automorphism. -/
def galWittCFlat (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    WittVector p (CFlat p) ≃ₗ[ℤ_[p]] WittVector p (CFlat p) where
  __ := MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (WittVector p (CFlat p)) σ
  map_smul' c x := by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, WittVector.smul_def,
      TauCeti.WittVector.map_padicIntHom]

theorem galWittCFlat_apply (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : WittVector p (CFlat p)) : galWittCFlat σ x = σ • x :=
  -- the linear equivalence is built on the action
  rfl

/-- The action of `σ` on `W(C♭)` is semilinear over its action on `A_inf`. -/
theorem galWittCFlat_smul (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : WittVector p (CFlat p)) :
    galWittCFlat σ (r • x) = (σ • r) • galWittCFlat σ x := by
  simp only [galWittCFlat_apply, Algebra.smul_def, smul_mul', RingHom.algebraMap_toAlgebra,
    WittVector.map_algebraMap_fractionRing_smul]

theorem frobWittCFlat_galWittCFlat (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : WittVector p (CFlat p)) :
    frobWittCFlat (galWittCFlat σ x) = galWittCFlat σ (frobWittCFlat x) := by
  simp only [frobWittCFlat_apply, galWittCFlat_apply, WittVector.frobeniusEquiv_apply,
    WittVector.frobenius_smul]

theorem algebraMap_bDeRham_apply (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (BDeRham 𝓞_ℂ_[p] p) r =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
        (TauCeti.toBDeRhamPlus 𝓞_ℂ_[p] p r) := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]

theorem galQp_smul_algebraMap_bDeRham (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    σ • algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (BDeRham 𝓞_ℂ_[p] p) r =
      algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (BDeRham 𝓞_ℂ_[p] p) (σ • r) := by
  rw [algebraMap_bDeRham_apply, algebraMap_bDeRham_apply,
    BDeRham.smul_algebraMap_eq_algebraMap_smul, BDeRhamPlus.smul_toBDeRhamPlus]

/-- `σ (a b) = σ(a) σ(b)` for `a ∈ A_inf` and `b ∈ B_dR`. -/
theorem galQp_smul_ainf_smul (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (b : BDeRham 𝓞_ℂ_[p] p) :
    σ • (a • b) = (σ • a) • (σ • b) := by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', galQp_smul_algebraMap_bDeRham]

/-- The Galois action on `B_dR` is `ℤ_[p]`-linear. -/
theorem galQp_smul_padicInt_smul (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (z : ℤ_[p])
    (b : BDeRham 𝓞_ℂ_[p] p) : σ • (z • b) = z • (σ • b) := by
  rw [← algebraMap_smul (WittVector p (PreTilt 𝓞_ℂ_[p] p)) z b, galQp_smul_ainf_smul,
    ← algebraMap_smul (WittVector p (PreTilt 𝓞_ℂ_[p] p)) z (σ • b), RingHom.algebraMap_toAlgebra,
    WittVector.smul_def, TauCeti.WittVector.map_padicIntHom]

/-- A `B_dR⁺`-submodule of `B_dR` is stable under `A_inf`. -/
theorem ainf_smul_mem_bDeRham {W : Submodule (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)}
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) {b : BDeRham 𝓞_ℂ_[p] p} (hb : b ∈ W) : r • b ∈ W := by
  rw [Algebra.smul_def, algebraMap_bDeRham_apply, ← Algebra.smul_def]
  exact W.smul_mem _ hb

/-- The powers of the Frobenius of `A_inf` commute with the Galois action. -/
theorem frobeniusEquiv_pow_smul (a : ℕ) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) ^ a) (σ • r) =
      σ • (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) ^ a) r := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_smul]

/-- The inverse powers of the Frobenius of `A_inf` commute with the Galois action. -/
theorem frobeniusEquiv_pow_inv_smul (a : ℕ) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) ^ a)⁻¹ (σ • r) =
      σ • (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) ^ a)⁻¹ r := by
  apply (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) ^ a).injective
  rw [frobeniusEquiv_pow_smul, ← RingAut.mul_apply, ← RingAut.mul_apply, mul_inv_cancel,
    RingAut.one_apply, RingAut.one_apply]

/-- `φ ^ {-a}` followed by `A_inf → B_dR` is `TauCeti.shiftedToBDeRham`. -/
theorem shiftedToBDeRham_eq_algebraMap (a : ℕ) (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    TauCeti.shiftedToBDeRham 𝓞_ℂ_[p] p a r =
      algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (BDeRham 𝓞_ℂ_[p] p)
        ((WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) ^ a)⁻¹ r) := by
  rw [TauCeti.shiftedToBDeRham_apply, TauCeti.shiftedToBDeRhamPlus_apply,
    algebraMap_bDeRham_apply, RingAut.inv_apply]

/-- `φ ^ {-a}` followed by `A_inf → B_dR` is Galois equivariant. -/
theorem smul_shiftedToBDeRham (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : ℕ)
    (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    σ • TauCeti.shiftedToBDeRham 𝓞_ℂ_[p] p a r = TauCeti.shiftedToBDeRham 𝓞_ℂ_[p] p a (σ • r) := by
  rw [shiftedToBDeRham_eq_algebraMap, shiftedToBDeRham_eq_algebraMap,
    galQp_smul_algebraMap_bDeRham, frobeniusEquiv_pow_inv_smul]

end TauCeti.PadicComplexInt
