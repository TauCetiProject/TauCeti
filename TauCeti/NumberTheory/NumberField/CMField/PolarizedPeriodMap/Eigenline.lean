/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Reflection
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMType.PeriodMap.StdCoordinates

/-!
# An eigenline of the CM action on a polarized period map

Let `x` be a polarized period map onto `V` for PEL data `D` over a CM field `E`
(`TauCeti.PolarizedPeriodMap`), with `ℓ` a negative reflection. By
`TauCeti.CMType.IsPeriodMap.exists_eigenline`, the first coordinate axis of the standard
coordinates `V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` (`TauCeti.CMType.IsPeriodMap.exists_std_equiv`) is a
line `ℂ · Y`, with `Y ∈ V` nonzero, on which every `c ∈ E` acts through `Q`
(`TauCeti.PolarizedPeriodMap.scalarAction`) by the base embedding `φ₀ (c)`.

`TauCeti.PolarizedPeriodMap.exists_eigenline` records this line together with the following further
fact, which feeds the signature-condition characterization
(`TauCeti.SchemePointTopology.IsUniformization.hasSignature_iff`) when the family is spread out
over a scheme: for every integer `b`, the operator `w ↦ (conj β − b) · w − φ₀ (β − b) · w`, with
`conj β − b` acting through `Q`, maps all of `V` into the line `ℂ · Y`. Away from the first axis
the two agree, because `conj φ₀ (conj β − b) = φ₀ (β − b)` on `ℂⁿ⁻¹` and, by the conjugate form
`φ (conj β) = φ₀ (β)` of the PEL datum (`TauCeti.PELData.map_star_beta`), also
`φ (conj β − b) = φ₀ (β − b)` on each `φ`-block.

## Main results

* `TauCeti.PolarizedPeriodMap.exists_eigenline`: the eigenline `ℂ · Y` for the action of `E`, into
  which `conj β − b` minus the scalar `φ₀ (β − b)` maps `V` for every integer `b`.

## Provenance

Adapted from the field `exists_eigenline` of `New.ThetaTori.ThetaTorus` in
`src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean` of leanprover-community/riemann-hypothesis at
commit `bc0e48a9c6` (lineage: grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the eigenline is cut out on the data of a theta
torus; here it is built from the eigenline of the period map
(`TauCeti.CMType.IsPeriodMap.exists_eigenline`) and the PEL datum.
-/

public section

noncomputable section

open Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- **An eigenline of the CM action.** If `ℓ` is a negative reflection, then there is a nonzero
`Y ∈ V` on which every `c ∈ E` acts through `Q` by the base embedding `φ₀ (c)`, and such that for
every integer `b` and every `w ∈ V`, `(conj β − b) · w − φ₀ (β − b) · w` lies in the line
`ℂ · Y`. -/
theorem exists_eigenline (hℓ : ℓ.IsNegReflection) :
    ∃ Y : V, Y ≠ 0 ∧ (∀ c : E, x.scalarAction c Y = (φ₀ : E →+* ℂ) c • Y) ∧
      ∀ (b : ℤ) (w : V),
        x.scalarAction (star (D.beta : E) - b) w -
            (φ₀ : E →+* ℂ) ((D.beta : E) - b) • w ∈ Submodule.span ℂ {Y} := by
  obtain ⟨Y, hY0, hYact, hYspan⟩ := x.isPeriodMap.exists_eigenline hℓ
  have hact (c : E) (v : V) : x.scalarAction c v = x.isPeriodMap.scalarAction c v := by
    rw [← ContinuousLinearMap.coe_coe (x.scalarAction c), x.coe_scalarAction]
  refine ⟨Y, hY0, fun c ↦ (hact c Y).trans (hYact c), fun b w ↦ ?_⟩
  have hstar : star ((φ₀ : E →+* ℂ) (star (D.beta : E) - b)) =
      (φ₀ : E →+* ℂ) ((D.beta : E) - b) := by
    rw [← IsCMField.complexEmbedding_star]
    congr 1
    rw [star_sub, star_star, star_intCast]
  rw [hact, ← hstar]
  refine hYspan (star (D.beta : E) - b) (fun φ hφ ↦ ?_) w
  rw [hstar, map_sub, map_sub, map_intCast, map_intCast, D.map_star_beta hφ]

end TauCeti.PolarizedPeriodMap
