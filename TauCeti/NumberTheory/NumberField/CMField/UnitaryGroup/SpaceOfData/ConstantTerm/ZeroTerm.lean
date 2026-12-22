/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Rational

/-!
# The constant term along positive degree is a zero term

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame, `θ` a bounded form
on `𝒮(V)` invariant under the rational vectors of `V`, and `D = (k, l, ι)` an isotropic splitting
of `V` over `V₀`. The mean of `θ (ϱ (x⁻¹ a) f)` over the adelic points of the span `Z` of the
columns of `k`, modulo rational points, is the mean `ℓ_D(f)` along the frame `k`: the map
`b ↦ k b` from `𝔸^p / E^p` to `Z(𝔸) / Z(E)` carries the invariant probability to the invariant
probability.

For a degree `deg` on the coordinates with `J r r' = 0` when `deg r + deg r' > 0`, and `Z = Z₊` the
vectors of positive degree, this computes the constant term at `w`
(`TauCeti.FramedHermitianSpace.constantTerm`) as the value `θ₀(ev_D(ϱ(x⁻¹ w) f))` of a theta
functional `θ₀` of `V₀` at the zero term of `D`. At a rational vector `γ` it is the value of `θ₀`
at the slice of `f` at `k* J γ`, a term of the expansion of `θ(f)` along `D`.

## Main results

* `TauCeti.IsotropicSplitting.mem_adelicPoints_range_k_iff`: the adelic points of the span of `k`
  are the vectors `k b`, `b ∈ 𝔸^p`.
* `TauCeti.IsotropicSplitting.subspaceMean_eq_kMean`: the mean over the adelic points of the span
  of `k` is the mean along the frame `k`.
* `TauCeti.IsotropicSplitting.constantTerm_eq_apply_zeroTerm`: the constant term is `θ₀` of the zero
  term.
* `TauCeti.IsotropicSplitting.constantTerm_algebraMap_comp_eq_apply_slice`: the constant term at a
  rational vector is `θ₀` of a rational slice.

## References

Adapted from `New.Grading.constTerm_eq_theta_zeroTerm` and the first half of
`New.Grading.exists_equiv_constTerm_eq_theta_slice` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the space is a space of graded
homomorphisms, `θ` and `θ₀` are the canonical theta functionals and `k` is the inclusion of the
coordinates of positive degree; here `V`, `θ` and `θ₀` are arbitrary and `k` is any frame spanning
the vectors of positive degree.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- The vectors `x⁻¹ k b`, `b ∈ 𝔸^p`, are the coordinates of the adelic points of the span of the
columns of `k`. -/
theorem mem_adelicPoints_range_k_iff {a : n → 𝔸[E]} :
    a ∈ (LinearMap.range D.k.mulVecLin).adelicPoints ↔ ∃ b, V.frameCoords (D.kVec b) = a := by
  rw [range_mulVecLin, Submodule.mem_adelicPoints_span_range_iff]
  simp only [frameCoords_kVec]
  exact (adelicVectorEquiv (𝓞 E) E p).surjective.exists

/-! ### The mean along the frame and the mean over the adelic points of its span -/

variable {Φ : CMType E} (W : WeilData Φ)

/-- The continuous surjection `b ↦ k b` from `𝔸^p` to the adelic points of the span `Z` of the
columns of `k`. -/
private def kVecHom {Z : Submodule E (n → E)} (hZ : LinearMap.range D.k.mulVecLin = Z) :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →+ Z.adelicPoints where
  toFun b := ⟨V.frameCoords (D.kVec b), by
    rw [← hZ]
    exact D.mem_adelicPoints_range_k_iff.2 ⟨b, rfl⟩⟩
  map_zero' := by ext1; simp
  map_add' b b' := by ext1; simp

/-- **The mean along the frame `k` is the mean over the adelic points of its span.** Let `Z` be the
span of the columns of the isotropic frame `k` of a splitting. For a form `θ` on `𝒮(V)` invariant
under the rational vectors of `V` and right-invariant probability measures on `Z(𝔸) / Z(E)` and on
`𝔸^p / E^p`, the mean of `θ (ϱ (x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)` is the mean
`ℓ_D(f) = ∫ θ (ϱ (x⁻¹ k b) f) db`. -/
theorem subspaceMean_eq_kMean {Z : Submodule E (n → E)} (hZ : LinearMap.range D.k.mulVecLin = Z)
    (hiso : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθZ : ∀ γ ∈ Z, ∀ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
    (hθ : IsLatticeInvariant V.rationalVectors θ)
    [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
    [BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
    (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [IsProbabilityMeasure ν]
    [ν.IsAddRightInvariant]
    (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)) [IsProbabilityMeasure μ]
    [μ.IsAddRightInvariant] (f : W.spaceOfData s) :
    V.subspaceMean W hiso hθZ ν f = D.kMean W μ hθ f := by
  -- the map `𝔸^p / E^p → Z(𝔸) / Z(E)` induced by `b ↦ k b`
  have hle : (FramedHermitianSpace.standard E p).rationalVectors.range ≤
      Z.rationalPoints.comap (D.kVecHom hZ) := by
    rintro _ ⟨γ, rfl⟩
    refine Submodule.mem_rationalPoints_iff.2
      ⟨D.k *ᵥ γ, hZ.le (LinearMap.mem_range_self D.k.mulVecLin γ), ?_⟩
    simp [kVecHom, Function.comp_def]
  have hcont : Continuous (D.kVecHom hZ) :=
    (V.frameCoords.continuous.comp (map_continuous D.kVec)).subtype_mk _
  have hsurj : Function.Surjective (D.kVecHom hZ) := by
    rintro ⟨a, ha⟩
    rw [← hZ] at ha
    obtain ⟨b, hb⟩ := D.mem_adelicPoints_range_k_iff.1 ha
    exact ⟨b, Subtype.ext hb⟩
  let φ := QuotientAddGroup.map _ Z.rationalPoints (D.kVecHom hZ) hle
  have hφ : Continuous φ := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1
    (QuotientAddGroup.continuous_mk.comp hcont)
  have hφs : Function.Surjective φ := QuotientAddGroup.map_surjective_of_surjective _ _ _
    (QuotientAddGroup.mk_surjective.comp hsurj) hle
  rw [FramedHermitianSpace.subspaceMean_apply, kMean_apply,
    ← Measure.integral_comp_eq_of_isAddRightInvariant μ ν φ hφ.measurable hφs
      (V.integrable_apply_dataHeisenbergRep_out W hiso hθZ ν f).aestronglyMeasurable]
  congr with q
  have hq : φ q = (D.kVecHom hZ q.out : Z.adelicPoints ⧸ Z.rationalPoints) := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' q]
    exact QuotientAddGroup.map_mk _ _ _ hle _
  rw [hq, V.apply_dataHeisenbergRep_out_mk W hiso hθZ]
  simp [kVecHom]

/-! ### The constant term and the zero term -/

variable {deg : n → ℤ} (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E deg).adelicPoints ⧸ (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range)) [IsProbabilityMeasure μ]
  [μ.IsAddRightInvariant]
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)
  (hD : LinearMap.range D.k.mulVecLin = posDegreeSubspace E deg)

include h₄ h₇ hθ₀ hD in
/-- **The constant term is the theta value of the zero term.** Let `J r r' = 0` when
`deg r + deg r' > 0` and let the columns of `k` span the vectors of positive degree. Then the
constant term of `f` at an adelic vector `w` is `θ₀(ev_D(ϱ(x⁻¹ w) f))`. Here `E` contains primitive
fourth and seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` is a
theta functional of `V₀`, and all measures are right-invariant probability measures. -/
theorem constantTerm_eq_apply_zeroTerm (w : n → 𝔸[E]) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w f =
      θ₀ (D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (V.frameCoords.symm w) f)) := by
  have hθ' := (W.isLatticeInvariant_rationalVectors_iff V).2 hθ
  have h := D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ' h₄ h₇ hθ₀
    (W.dataHeisenbergRep s (V.frameCoords.symm w) f) 0
  rw [HeisenbergDatum.Representation.zero_apply, map_zero,
    HeisenbergDatum.Representation.zero_apply] at h
  rw [h, FramedHermitianSpace.constantTerm_eq_subspaceMean,
    D.subspaceMean_eq_kMean W hD _ _ hθ' ν μ]

include h₄ h₇ hθ₀ hD in
/-- **The constant term at a rational vector is the theta value of a rational slice**: for
`γ ∈ E^n`, the constant term of `f` at `γ` is `θ₀(f[k* J γ])`, under the assumptions of
`TauCeti.IsotropicSplitting.constantTerm_eq_apply_zeroTerm`. -/
theorem constantTerm_algebraMap_comp_eq_apply_slice (γ : n → E) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ) f =
      θ₀ (D.slice W μ θ θ₀
        ((FramedHermitianSpace.standard E p).rationalVectors (D.lCoord *ᵥ γ)) f) := by
  have h := D.apply_slice_rationalVectors_dataHeisenbergRep W μ θ₀
    ((W.isLatticeInvariant_rationalVectors_iff V).2 hθ) 0 γ f
  rw [map_zero, slice_zero, zero_add] at h
  rw [D.constantTerm_eq_apply_zeroTerm W hdeg hθ ν μ h₄ h₇ hθ₀ hD,
    ← FramedHermitianSpace.rationalVectors_eq_frameCoords_symm, h]

end IsotropicSplitting

end TauCeti
