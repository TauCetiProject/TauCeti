/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier

/-!
# The rational slices sum to the theta value, and slices of a moved vacuum

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `θ` a
bounded form on `𝒮(V)` invariant under the rational vectors of `V`, `θ₀` a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, and `μ` a right-invariant
probability measure on `𝔸^p / E^p`, with `E` containing primitive fourth and seventh roots of
unity. Wiener's bound for the slices makes the family `θ₀(f[ξ])`, `ξ ∈ E^p`, summable, so its sum
is `θ(f)`. For `g` adapted to `t`, the slices of `ω(g) vac` are `c |vac(t* x)|² vac₀`, and `c ≠ 0`
when `θ ≠ 0`, since otherwise the zero term would vanish on all translates of `ω(g) vac`.
Superposing translates of the vacuum gives the slices of `ω(g) f` for every `f`.

## Main results

* `TauCeti.IsotropicSplitting.hasSum_apply_slice_rationalVectors`:
  `θ(f) = ∑_{ξ ∈ E^p} θ₀(f[ξ])`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum`: for `g`
  adapted to `t` and `θ ≠ 0` there is `c ≠ 0` with `(ω(g) vac)[x] = c |vac(t* x)|² vac₀`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_ne_zero_slice_dataWeilRep_eq_integral`: for `g`
  adapted to `t` and `θ ≠ 0` there is `c ≠ 0` with
  `(ω(g) f)[x] = c ∫ ⟨ϱ(y) vac, f⟩ β_1(x + (x + a_y), b_y) |vac(t*(x + a_y))|² ϱ(w_y) vac₀ dλ(y)`,
  where `a_y`, `w_y`, `b_y` are the coordinates of `g y` in the splitting and `λ` is the measure
  `W.vacuumMeasure n` of the adelic vacuum on `𝔸^n`.

## References

Ported from `New.Space.Splitting.hasSum_theta_slice` and
`New.Space.Splitting.IsAdapted.slice_omega_vacElem` in `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The theta value is the sum of the theta values of the rational slices**:
`θ(f) = ∑_{ξ ∈ E^p} θ₀(f[ξ])`. Here `E` contains primitive fourth and seventh roots of unity, `θ`
is invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
right-invariant probability measure on the core quotient, and the slices are taken against a
right-invariant probability measure `μ` on `𝔸^p / E^p`. -/
theorem hasSum_apply_slice_rationalVectors (f : W.spaceOfData s) :
    HasSum (fun ξ : p → E ↦
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f)) (θ f) :=
  D.hasSum_apply_slice W μ hθ h₄ h₇ hθ₀ <|
    (((D.isMixedLaw_slice W μ hθ hθ₀).summable_norm_rationalVectors W h₄ h₇ f).mul_left
      ‖θ₀‖).of_norm_bounded fun _ ↦ θ₀.le_opNorm _

include hθ h₄ h₇ hθ₀ in
/-- **The slices of a moved vacuum.** Let `g` be adapted to `t` and `θ ≠ 0`. There is `c ≠ 0`
with `(ω(g) vac)[x] = c |vac(t* x)|² vac₀` for all `x ∈ 𝔸^p`. Here `E` contains primitive fourth
and seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta
functional of `V₀` for a right-invariant probability measure on the core quotient, and the slices
are taken against a right-invariant probability measure `μ` on `𝔸^p / E^p`. -/
theorem IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum {g : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.IsAdapted g t) (h_ne : θ ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∀ x, D.slice W μ θ θ₀ x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (c * ‖W.adelicVacuum p
        (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)‖
          ^ 2) • W.dataVacuum s₀ := by
  have hT := D.isMixedLaw_slice W μ hθ hθ₀
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  refine ⟨c, fun hc₀ ↦ D.zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne ?_, hc⟩
  refine W.hom_ext_dataWeilRep h₄ h₇ (L' := 0) g fun y ↦ ?_
  rw [dataWeilRep_dataHeisenbergRep,
    ← D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec (g • y), ← slice_zero,
    (isMixedLaw_iff D W).1 hT, hc, hc₀, zero_mul, zero_smul, map_zero, smul_zero]
  simp

include hθ h₄ h₇ hθ₀ in
/-- **The slices of a moved vector.** Let `g` be adapted to `t`, `θ ≠ 0`, and write
`g y = x⁻¹(l a_y + ι x₀ w_y + k b_y)` in the coordinates `lCoordVec`, `ιCoordVec` and
`kCoordVec` of the splitting. There is `c ≠ 0` with
`(ω(g) f)[x] = c ∫ ⟨ϱ(y) vac, f⟩ β_1(x + (x + a_y), b_y) |vac(t*(x + a_y))|² ϱ(w_y) vac₀ dλ(y)`
for all `x` and `f`, where `λ` is the measure `W.vacuumMeasure n` of the adelic vacuum on `𝔸^n`.
Here `E` contains primitive fourth and seventh roots of unity, `θ` is
invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
right-invariant probability measure on the core quotient, and the slices are taken against a
right-invariant probability measure `μ` on `𝔸^p / E^p`. -/
theorem IsAdapted.exists_ne_zero_slice_dataWeilRep_eq_integral {g : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.IsAdapted g t) (h_ne : θ ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∀ x f, D.slice W μ θ θ₀ x (W.dataWeilRep s h₄ h₇ g f) = c • ∫ y,
      (ReproducingModel.innerSL (W.dataHeisenbergRep s y (W.dataVacuum s)) f *
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1
          (x + (x + D.lCoordVec (g • y))) (D.kCoordVec (g • y)) *
        ‖W.adelicVacuum p
          (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
            (x + D.lCoordVec (g • y)))‖ ^ 2) •
        W.dataHeisenbergRep s₀ (D.ιCoordVec (g • y)) (W.dataVacuum s₀) ∂W.vacuumMeasure n := by
  obtain ⟨c, hc_ne, hc⟩ :=
    IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum D W μ hθ h₄ h₇ hθ₀ hg h_ne
  refine ⟨c, hc_ne, fun x f ↦ ?_⟩
  rw [(D.isMixedLaw_slice W μ hθ hθ₀).apply_dataWeilRep_eq_integral W h₄ h₇ hc x f,
    ← integral_smul]
  congr! 2 with y
  rw [smul_smul]
  congr 1
  ring

end IsotropicSplitting

end TauCeti
