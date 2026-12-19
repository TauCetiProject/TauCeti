/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.BasicOpen
public import TauCeti.AlgebraicGeometry.Cohomology.Support.Integral
public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Example: local cohomology of a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and maximal ideal
`𝔪 = (ϖ)`. On `Spec R` the closed point `V(𝔪)` is the complement `V(ϖ)` of the basic open `D(ϖ)`,
which is the generic point. Then `H⁰_𝔪(Spec R, 𝒪) = 0`, since `Spec R` is integral and the closed
point is not everything, and `H¹_𝔪(Spec R, 𝒪) ≅ K / R`: `Spec R` is affine, so the long exact
sequence of supports identifies `H¹_{V(ϖ)}` with the cokernel of `R → R_ϖ`, and `R_ϖ = K`.
Since `R` is Noetherian, the comparison of geometric and native local cohomology
(`TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv`) carries this to Mathlib's native
local cohomology module: `H¹_𝔪(R) = (localCohomology 𝔪 1).obj R ≅ K / R`.

## Main declarations

* `TauCeti.AlgebraicGeometry.SupportDVRExample.mem_compl_basicOpen_uniformizer_iff`: `V(ϖ)` is
  the closed point.
* `TauCeti.AlgebraicGeometry.SupportDVRExample.subsingleton_cohomologyWithSupport_zero`:
  `H⁰_𝔪(Spec R, 𝒪) = 0`.
* `TauCeti.AlgebraicGeometry.SupportDVRExample.cohomologyWithSupportOneAddEquiv`:
  `H¹_𝔪(Spec R, 𝒪) ≅ K / R`.
* `TauCeti.AlgebraicGeometry.SupportDVRExample.localCohomologyOneAddEquiv`: the native
  `H¹_𝔪(R) ≅ K / R`.
-/

public section

open AlgebraicGeometry IsLocalRing

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.SupportDVRExample

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}

variable (ϖ) in
/-- The uniformizer `ϖ`, as a global function on `Spec R`. -/
abbrev uniformizer : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv ϖ

/-- A prime of `R` contains the maximal ideal exactly when it is the closed point of `Spec R`,
because the maximal ideal is maximal. -/
private theorem maximalIdeal_le_asIdeal_iff (x : PrimeSpectrum R) :
    maximalIdeal R ≤ x.asIdeal ↔ x = closedPoint R := by
  rw [PrimeSpectrum.ext_iff, closedPoint]
  exact ⟨fun h ↦ ((maximalIdeal.isMaximal R).eq_of_le x.isPrime.ne_top h).symm,
    fun h ↦ h.symm.le⟩

/-- The complement `V(ϖ)` of the basic open `D(ϖ)` of `Spec R` is the closed point `V(𝔪)`. -/
theorem mem_compl_basicOpen_uniformizer_iff (hϖ : Irreducible ϖ) (x : PrimeSpectrum R) :
    x ∈ ((Spec (.of R)).basicOpen (uniformizer ϖ)).compl ↔ x = closedPoint R := by
  -- Mathlib has no membership lemma for `Opens.compl`: `U.compl` is the closed set `⟨Uᶜ, _⟩`, so
  -- membership in it is `x ∉ U` by definition.
  change x ∉ (Spec (.of R)).basicOpen (uniformizer ϖ) ↔ _
  rw [basicOpen_eq_of_affine]
  refine (PrimeSpectrum.mem_basicOpen ϖ x).not.trans ?_
  rw [not_not, ← Ideal.span_singleton_le_iff_mem,
    ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
  exact maximalIdeal_le_asIdeal_iff x

/-- The complement `V(ϖ)` of the basic open `D(ϖ)` of `Spec R` is the zero locus `V(𝔪)` of the
maximal ideal. -/
theorem coe_compl_basicOpen_uniformizer (hϖ : Irreducible ϖ) :
    (((Spec (.of R)).basicOpen (uniformizer ϖ)).compl : Set (Spec (.of R))) =
      PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) :=
  Set.ext fun (x : PrimeSpectrum R) ↦ ((mem_compl_basicOpen_uniformizer_iff hϖ x).trans
    (maximalIdeal_le_asIdeal_iff x).symm).trans (PrimeSpectrum.mem_zeroLocus x _).symm

/-- **`H⁰_𝔪(Spec R, 𝒪) = 0`** for a discrete valuation ring `R`: the generic point is not the
closed point `V(ϖ)`, and `Spec R` is integral. -/
theorem subsingleton_cohomologyWithSupport_zero (hϖ : Irreducible ϖ) :
    Subsingleton ((Scheme.Modules.unit (Spec (.of R))).cohomologyWithSupport
      ((Spec (.of R)).basicOpen (uniformizer ϖ)).compl ⊤ 0) := by
  refine Scheme.Modules.subsingleton_cohomologyWithSupport_zero_unit _ fun h ↦ ?_
  -- The generic point `(0)` is not the closed point, since `ϖ ≠ 0` lies in `𝔪`.
  have := (mem_compl_basicOpen_uniformizer_iff hϖ ⟨⊥, Ideal.isPrime_bot⟩).1
    ((Set.eq_univ_iff_forall.1 h) _)
  rw [PrimeSpectrum.ext_iff] at this
  have h𝔪 : ϖ ∈ (closedPoint R).asIdeal := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  rw [← this] at h𝔪
  exact hϖ.ne_zero (Ideal.mem_bot.1 h𝔪)

variable (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- **`H¹_𝔪(Spec R, 𝒪) ≅ K / R`** for a discrete valuation ring `R` with fraction field `K`: the
first cohomology of the structure sheaf with supports in the closed point `V(ϖ)` is the quotient of
`K` by the image of `R`, since `K` is the localization of `R` away from `ϖ`. -/
abbrev cohomologyWithSupportOneAddEquiv (hϖ : Irreducible ϖ) :
    (Scheme.Modules.unit (Spec (.of R))).cohomologyWithSupport
        ((Spec (.of R)).basicOpen (uniformizer ϖ)).compl ⊤ 1 ≃+
      K ⧸ (algebraMap R K).toAddMonoidHom.range :=
  have : IsLocalization.Away ϖ K := hϖ.isLocalizationAway_fractionRing
  Scheme.Modules.cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv ϖ K

/-- **The native `H¹_𝔪(R) ≅ K / R`** for a discrete valuation ring `R` with fraction field `K`:
Mathlib's local cohomology module `(localCohomology 𝔪 1).obj R`, a colimit of `Ext` groups, is
identified with the geometric `H¹_𝔪(Spec R, 𝒪)` because `R` is Noetherian, and the latter is
`K / R` (`cohomologyWithSupportOneAddEquiv`). -/
def localCohomologyOneAddEquiv (hϖ : Irreducible ϖ) :
    (localCohomology (maximalIdeal R) 1).obj (ModuleCat.of R R) ≃+
      K ⧸ (algebraMap R K).toAddMonoidHom.range :=
  -- `tilde R` is the structure sheaf `𝒪_{Spec R}` by definition (`AlgebraicGeometry.tildeSelf`)
  (cohomologyWithSupportTildeAddEquiv (A := .of R) (maximalIdeal R) _
    (coe_compl_basicOpen_uniformizer hϖ) (ModuleCat.of R R) 1).symm.trans
    (cohomologyWithSupportOneAddEquiv K hϖ)

end TauCeti.AlgebraicGeometry.SupportDVRExample

end
