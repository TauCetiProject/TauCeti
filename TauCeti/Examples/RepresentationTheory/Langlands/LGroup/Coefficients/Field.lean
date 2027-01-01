/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Field

/-!
# Examples of coefficient fields of `ℓ`-adic parameters

Let `G` be an affine group of finite type over `ℤ`, for example the pinned dual group of a reductive
group. The results of `TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Field` are applied
to the Weil group of a nonarchimedean local field, to an absolute Galois group, and to a locally
compact group with a degree that has compact kernel. The coefficients of the parameters are in
`PadicAlgCl ℓ`, and `ℓ` may be the residue characteristic.
-/

open CategoryTheory SemidirectProduct
open TauCeti TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat TauCeti.Langlands

namespace TauCeti.Langlands.LGroup.CoefficientFieldChecks

variable {ℓ : ℕ} [Fact ℓ.Prime] {H : _root_.CommHopfAlgCat.{0} ℤ} [Algebra.FiniteType ℤ H]

/-- A continuous crossed cocycle of the Weil group of a nonarchimedean local field with values in
`G(PadicAlgCl ℓ)` comes from one with values in `G(E)` for a finite extension `E` of `ℚ_[ℓ]`. -/
example {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {σ : WeilGroup F →* Aut H} {c : CrossedCocycle (pointsAction σ (PadicAlgCl ℓ))}
    (hc : Continuous c) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∃ c' : CrossedCocycle (pointsAction σ E), Continuous c' ∧
        c'.map _ (mapValue_pointsAction σ (IsScalarTower.toAlgHom ℤ E (PadicAlgCl ℓ))) = c :=
  CrossedCocycle.exists_finiteDimensional_map_eq_padicAlgCl ℚ_[ℓ] hc
    (isCompactlyGeneratedGroup_weilGroup F)

/-- A continuous homomorphism from an absolute Galois group to the L-group with coefficients in
`PadicAlgCl ℓ` comes from one with coefficients in a finite extension of `ℚ_[ℓ]`. -/
example {F : Type*} [Field F] {σ : Field.absoluteGaloisGroup F →* Aut H}
    (φ : Field.absoluteGaloisGroup F →ₜ* LGroup σ (PadicAlgCl ℓ)) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∃ ψ : Field.absoluteGaloisGroup F →ₜ* LGroup σ E, ∀ γ,
        LGroup.mapValue σ (IsScalarTower.toAlgHom ℤ E (PadicAlgCl ℓ)) (ψ γ) = φ γ :=
  φ.exists_finiteDimensional_mapValue_eq_padicAlgCl ℚ_[ℓ] isCompactlyGeneratedGroup_of_compactSpace

/-- The same for a locally compact group `Γ` with a homomorphism to `ℤ` that has compact kernel,
such as the Weil group of a global function field. -/
example {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    {d : Γ →* Multiplicative ℤ} (hd : IsCompact (d.ker : Set Γ)) {σ : Γ →* Aut H}
    (φ : Γ →ₜ* LGroup σ (PadicAlgCl ℓ)) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∃ ψ : Γ →ₜ* LGroup σ E, ∀ γ,
        LGroup.mapValue σ (IsScalarTower.toAlgHom ℤ E (PadicAlgCl ℓ)) (ψ γ) = φ γ :=
  φ.exists_finiteDimensional_mapValue_eq_padicAlgCl ℚ_[ℓ] (.of_isCompact_ker hd)

end TauCeti.Langlands.LGroup.CoefficientFieldChecks
