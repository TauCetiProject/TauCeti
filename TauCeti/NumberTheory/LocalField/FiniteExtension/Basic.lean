/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Basic

/-!
# Finite extensions of a nonarchimedean local field are local fields

For a finite extension `M/K` of a nonarchimedean local field, the spectral-norm structures from
`TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic` make `M` complete and locally compact,
and hence a nonarchimedean local field. The algebraic-extension construction and uniqueness
results need only algebraicity; this file supplies the consequences that need finite dimension.

## Main results

* `TauCeti.algebraicExtensionNormedField_completeSpace`: completeness of the spectral norm on a
  finite extension.
* `TauCeti.finiteExtension_isNonarchimedeanLocalField`: the constructed topology and valuative
  relation make the finite extension a nonarchimedean local field.
* `TauCeti.finiteExtension_isLocalField`: a finite extension of any local field is a local field.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §6.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter II, §2.
-/

public section

open ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (M : Type*) [Field M] [Algebra K M] [Module.Finite K M]

/-- A finite extension of a nonarchimedean local field is complete for the norm of
`algebraicExtensionNormedField K M`. -/
theorem algebraicExtensionNormedField_completeSpace :
    letI := algebraicExtensionNormedField K M
    CompleteSpace M := by
  let _ := normalizedNontriviallyNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  exact spectralNorm.completeSpace K M

/-- A finite extension `M` of a nonarchimedean local field `K`, with the topology and valuative
relation of the spectral norm, is a nonarchimedean local field. -/
theorem finiteExtension_isNonarchimedeanLocalField :
    @IsNonarchimedeanLocalField M _ (algebraicExtensionValuativeRel K M)
      (algebraicExtensionNormedFieldTopology K M) := by
  let _ := algebraicExtensionNormedField K M
  let _ := algebraicExtensionValuativeRel K M
  let _ := normalizedNontriviallyNormedField K
  have := normalizedNormedField_isUltrametricDist K
  have := normalizedNormedField_completeSpace K
  have := algebraicExtensionNormedField_isUltrametricDist K M
  have := algebraicExtension_isValuativeTopology K M
  -- Local compactness: `K` is locally compact for its norm, so the finite-dimensional normed
  -- `K`-space `M` is proper.
  have : @LocallyCompactSpace K (normalizedNormedFieldTopology K) := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  let _ := spectralNorm.normedSpace K M
  have : ProperSpace M := FiniteDimensional.proper K M
  -- Nontriviality: an element of `K` of valuation strictly between `0` and `1` keeps its
  -- absolute value in `M`.
  have : ValuativeRel.IsNontrivial M := by
    have := Valuation.Compatible.ofValuation (NormedField.valuation (K := M))
    refine (isNontrivial_iff_isNontrivial NormedField.valuation).2 ?_
    obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
    refine ⟨⟨algebraMap K M y, by simpa using hy0, fun h => ?_⟩⟩
    have h' : ‖algebraMap K M y‖ = 1 := by simpa using congrArg NNReal.toReal h
    rw [algebraicExtensionNormedField_norm_algebraMap] at h'
    exact ((normalizedAbsoluteValue_lt_one_iff y).2 hy1).ne (mod_cast h')
  exact { }

/-- **A finite extension of a local field is a local field.** In the nonarchimedean case this is
`TauCeti.finiteExtension_isNonarchimedeanLocalField`; a finite extension of a field isomorphic to
`ℝ` is isomorphic to `ℝ` or `ℂ`, and a finite extension of a field isomorphic to `ℂ` is
isomorphic to `ℂ`. -/
theorem finiteExtension_isLocalField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (hK : IsLocalField K) : IsLocalField L := by
  rw [isLocalField_iff]
  rcases (isLocalField_iff K).1 hK with ⟨hval, htop, hloc⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let := hval
    let := htop
    have := hloc
    exact Or.inl ⟨_, _, finiteExtension_isNonarchimedeanLocalField K L⟩
  · let : Algebra ℝ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have : FiniteDimensional ℝ L :=
      Module.Finite.of_equiv_equiv e (RingEquiv.refl L)
        (by ext; simp [RingHom.algebraMap_toAlgebra])
    rcases Real.nonempty_algEquiv_or L with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inr (Or.inl ⟨φ.toRingEquiv⟩)
    · exact Or.inr (Or.inr ⟨φ.toRingEquiv⟩)
  · let : Algebra ℂ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have : FiniteDimensional ℂ L :=
      Module.Finite.of_equiv_equiv e (RingEquiv.refl L)
        (by ext; simp [RingHom.algebraMap_toAlgebra])
    exact Or.inr (Or.inr ⟨(RingEquiv.ofBijective (algebraMap ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))).symm⟩)

end TauCeti
