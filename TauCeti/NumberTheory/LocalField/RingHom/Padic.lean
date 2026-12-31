/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.RingHom.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.Padics.FractionField

/-!
# Ring homomorphisms from the p-adic numbers

A nonarchimedean local field admits at most one ring homomorphism from `ℚ_[p]`.
Such maps are automatically continuous and agree on the dense subfield `ℚ`.
In particular every endomorphism of `ℚ_[p]` is the identity. The same uniqueness holds for
a domain finite-dimensional over `ℚ_[p]`, which is automatically a field and needs no given
topology (`TauCeti.subsingleton_ringHom_padic_of_finiteDimensional`).

Consequently any ring homomorphism from a `ℚ_[p]`-algebra into a nonarchimedean
local field over `ℚ_[p]` is automatically linear over `ℚ_[p]`. The constructions
`RingHom.toPadicAlgHom` and `RingEquiv.toPadicAlgEquiv` express this linearity.
-/

public section

open ValuativeRel

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A nonarchimedean local field admits at most one ring homomorphism from `ℚ_[p]`. -/
instance Padic.subsingleton_ringHom : Subsingleton (ℚ_[p] →+* K) where
  allEq f g := Padic.ringHom_ext_of_continuous f.continuous_of_isNonarchimedeanLocalField
    g.continuous_of_isNonarchimedeanLocalField

namespace TauCeti

/-- There is only one ring homomorphism from `ℚ_[p]` to an integral domain finite-dimensional
over `ℚ_[p]`. The domain is automatically a field and needs no given topology. -/
theorem subsingleton_ringHom_padic_of_finiteDimensional (p : ℕ) [Fact p.Prime] (E : Type*)
    [CommRing E] [IsDomain E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] :
    Subsingleton (ℚ_[p] →+* E) := by
  let _ := fieldOfFiniteDimensional ℚ_[p] E
  let _ := algebraicExtensionValuativeRel ℚ_[p] E
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] E
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] E
  exact Padic.subsingleton_ringHom

end TauCeti

variable {K : Type*} [Semiring K] [Algebra ℚ_[p] K]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Algebra ℚ_[p] K']

namespace RingHom

/-- **Ring homomorphisms are `ℚ_[p]`-linear.** Every map into a nonarchimedean
local field over `ℚ_[p]` commutes with the structure maps from `ℚ_[p]`. -/
theorem comp_algebraMap_padic (f : K →+* K') :
    f.comp (algebraMap ℚ_[p] K) = algebraMap ℚ_[p] K' :=
  Subsingleton.elim _ _

/-- A ring homomorphism into a nonarchimedean local field over `ℚ_[p]`, as a homomorphism of
`ℚ_[p]`-algebras. -/
def toPadicAlgHom (f : K →+* K') : K →ₐ[ℚ_[p]] K' where
  __ := f
  commutes' r := RingHom.congr_fun (comp_algebraMap_padic f) r

@[simp]
theorem coe_toPadicAlgHom (f : K →+* K') : ⇑(toPadicAlgHom (p := p) f) = f := (rfl)

@[simp]
theorem toRingHom_toPadicAlgHom (f : K →+* K') : (toPadicAlgHom (p := p) f : K →+* K') = f :=
  (rfl)

end RingHom

namespace RingEquiv

/-- A ring isomorphism into a nonarchimedean local field over `ℚ_[p]`, as an isomorphism of
`ℚ_[p]`-algebras. -/
noncomputable def toPadicAlgEquiv (f : K ≃+* K') : K ≃ₐ[ℚ_[p]] K' :=
  AlgEquiv.ofCommutes f fun r ↦
    RingHom.congr_fun (RingHom.comp_algebraMap_padic (f : K →+* K')) r

@[simp]
theorem coe_toPadicAlgEquiv (f : K ≃+* K') : ⇑(toPadicAlgEquiv (p := p) f) = f := (rfl)

@[simp]
theorem toRingEquiv_toPadicAlgEquiv (f : K ≃+* K') :
    (toPadicAlgEquiv (p := p) f : K ≃+* K') = f :=
  (rfl)

@[simp]
theorem toPadicAlgEquiv_symm_apply (f : K ≃+* K') (y : K') :
    (toPadicAlgEquiv (p := p) f).symm y = f.symm y := (rfl)

end RingEquiv
