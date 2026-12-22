/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.NamedData

/-!
# Slices of named vacua at an adapted point

Let `D` be an isotropic splitting of `V` over `V₀` along `p`, `g` adapted to `t ∈ GL_p(𝔸)`, and
`T_ξ` a family with the mixed law of `D` with `T_0(ω(g) vac) = c vac₀`. For a set `A` of finite
places disjoint from its conjugate and a function `Ψ` that is Schwartz–Bruhat above `A`, the slice
of the moved named vacuum `ω(g)(Ψ·vac)` at a finite point `z` is a multiple of the named vacuum of
the slice `Ψ_z` of `Ψ`:

`T_{(t⁻¹)* finVec z}(ω(g)(Ψ·vac)) = c_z · Ψ_z·vac₀`,

where `c_z = c` if `z` is integral at every place outside `A ∪ conj A` and `0` otherwise. Applying
this twice gives a slice followed by the zero term of a splitting of the core.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_schrodingerOp_dataVacuum`: the slice
  of a named vacuum `Ψ·vac` at a finite point `z` is a multiple of the named vacuum `Ψ_z·vac₀` of
  the slice of `Ψ`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_zero_apply_schrodingerOp_dataVacuum`: a slice
  followed by the zero term of a splitting of the core, on a named vacuum.

## References

The slice of a named vacuum is extracted from `New.Exchange.slice_localDatum` in
`src/Lib/Weil/MixedModel/Slices.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean), where it is
an unnamed step of the slice of a local datum. The composite with a zero term follows the proof of
`New.Exchange.exists_lineTerm_localDatum` in `src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of the
same repository and commit.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {A : Set (HeightOneSpectrum (𝓞 E))}

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

include h₄ h₇ in
open scoped Classical in
/-- **The slice of a named vacuum at a finite point.** Let `T` have the mixed law of `D`, `g` be
adapted to `t`, and `T_0(ω(g) vac) = c vac₀`. Let `A` be disjoint from its conjugate and `Ψ` be
Schwartz–Bruhat above `A`. Then `T_{(t⁻¹)* finVec z}(ω(g)(Ψ·vac))` is `c_z` times the named vacuum
`Ψ_z·vac₀` of the slice `Ψ_z` of `Ψ` at `z`, where `c_z = c` if `z` is integral at every place
outside `A ∪ conj A` and `0` otherwise. -/
theorem IsAdapted.apply_dataWeilRep_schrodingerOp_dataVacuum (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    {c : ℂ} (hcD : T 0 (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) = c • W.dataVacuum s₀)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove A Ψ) (z : p → 𝔸ᶠ[E]) :
    T ((adelicInvStar t).adelicMulVec (W.finVec z))
        (W.dataWeilRep s h₄ h₇ g
          (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ (W.dataVacuum s))) =
      (if z ∈ integralBox (K := E) (A ∪ conjPlace ⁻¹' A)ᶜ then c else 0) •
        W.schrodingerOp s₀ hc ⟨D.sliceDatum g t W A Ψ z, W.mem_range_schrodingerCombination hc
          (hg.isSchwartzBruhatAbove_sliceDatum W A hc hΨ z)⟩ (W.dataVacuum s₀) := by
  -- The moved vacuum at the index `z − e_U z = e_{Uᶜ} z`, `U = A ∪ conj A`, is `c vac₀` exactly
  -- when `z` is integral outside `U`.
  have h_vac : T ((adelicInvStar t).adelicMulVec
      (W.finVec (z - projectPlaces (A ∪ conjPlace ⁻¹' A) z)))
        (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (if z ∈ integralBox (K := E) (A ∪ conjPlace ⁻¹' A)ᶜ then c else 0) • W.dataVacuum s₀ := by
    have h_sub : z - projectPlaces (A ∪ conjPlace ⁻¹' A) z =
        projectPlaces (A ∪ conjPlace ⁻¹' A)ᶜ z := by
      rw [projectPlaces_eq_smul, projectPlaces_eq_smul, ← one_sub_indicatorOne, sub_smul,
        one_smul]
    rw [h_sub, hg.apply_dataWeilRep_dataVacuum_finVec W h₄ h₇ hT hcD,
      mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles]
  rw [hg.apply_dataWeilRep_schrodingerOp W A h₄ h₇ hT hc hΨ, projOn_dataVacuum, h_vac, map_smul]

section Stages

variable {n₁ q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : FramedHermitianSpace E s₁} {D₂ : IsotropicSplitting V₀.gram V₁.gram q}
  {t₂ : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E]}
  {T₂ : ((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) → W.spaceOfData s₀ →L[ℂ] W.spaceOfData s₁}

include h₄ h₇ in
open scoped Classical in
/-- **A slice followed by a zero term on a named vacuum.** Let `D` be adapted at `1` to `t` and
`D₂`, a splitting of the core of `D`, adapted at `1` to `t₂`, with families `T`, `T₂` that have
the mixed laws and send the vacuum to `c vac₀` and `c₂ vac₁` at `0`. Let `A` be disjoint from its
conjugate and `Ψ` be Schwartz–Bruhat above `A`. Then `T₂_0(T_{(t⁻¹)* finVec z}(Ψ·vac))` is
`c_z c₂` times the named vacuum `(Ψ_z)_0·vac₁`, where `Ψ_z` is the slice of `Ψ` at `z` for `D`,
`(Ψ_z)_0` is its slice at `0` for `D₂`, and `c_z = c` if `z` is integral at every place outside
`A ∪ conj A` and `0` otherwise. -/
theorem IsAdapted.apply_zero_apply_schrodingerOp_dataVacuum (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted 1 t) (hT₂ : D₂.IsMixedLaw W T₂) (hg₂ : D₂.IsAdapted 1 t₂)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) {c c₂ : ℂ}
    (hcD : T 0 (W.dataVacuum s) = c • W.dataVacuum s₀)
    (hcD₂ : T₂ 0 (W.dataVacuum s₀) = c₂ • W.dataVacuum s₁)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove A Ψ) (z : p → 𝔸ᶠ[E]) :
    T₂ 0 (T ((adelicInvStar t).adelicMulVec (W.finVec z))
        (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ (W.dataVacuum s))) =
      (if z ∈ integralBox (K := E) (A ∪ conjPlace ⁻¹' A)ᶜ then c * c₂ else 0) •
        W.schrodingerOp s₁ hc ⟨D₂.sliceDatum 1 t₂ W A (D.sliceDatum 1 t W A Ψ z) 0,
          W.mem_range_schrodingerCombination hc (hg₂.isSchwartzBruhatAbove_sliceDatum W A hc
            (hg.isSchwartzBruhatAbove_sliceDatum W A hc hΨ z) 0)⟩ (W.dataVacuum s₁) := by
  -- `ω(1)` is the identity.
  have h₁ := hg.apply_dataWeilRep_schrodingerOp_dataVacuum W h₄ h₇ hT hc
    (by rwa [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]) hΨ z
  have h₂ := hg₂.apply_dataWeilRep_schrodingerOp_dataVacuum W h₄ h₇ hT₂ hc
    (by rwa [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply])
    (hg.isSchwartzBruhatAbove_sliceDatum W A hc hΨ z) 0
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h₁ h₂
  -- The index of the zero term is `0`, which is integral.
  rw [W.finVec_zero, map_zero] at h₂
  rw [h₁, map_smul, h₂, ite_eq_left (zero_mem _), smul_smul, ← ite_zero_mul]

end Stages

end IsotropicSplitting

end TauCeti
